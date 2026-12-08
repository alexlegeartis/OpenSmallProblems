import NayarTkoczBasis
import Mathlib.LinearAlgebra.Dual.Lemmas
namespace OSP.NayarFull
open Set Module
noncomputable section
variable {n k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem rowChart_exists (a : Fin n → E →L[ℝ] ℝ) (ha : RowInjective a) :
    ∃ k, Nonempty (RowChart a k) := by
  let A (i : Fin n) : Module.Dual ℝ E := (a i).toLinearMap
  let S := Submodule.span ℝ (Set.range A)
  have hS : S = ⊤ := by
    have hc : S.dualCoannihilator = ⊥ := by
      apply le_antisymm _ bot_le
      intro x hx
      rw [Submodule.mem_bot]
      apply ha
      funext i
      have he : ∀ f ∈ Set.range A, f x = 0 :=
         by
           have hx' : x ∈ ((Submodule.span ℝ (Set.range A)).dualCoannihilator : Set E) := hx
           rwa [Submodule.coe_dualCoannihilator_span] at hx'
      simpa [A] using he (A i) (Set.mem_range_self i)
    have hd := Subspace.dualCoannihilator_dualAnnihilator_eq (W := S)
    rw [hc, Submodule.dualAnnihilator_bot] at hd
    exact hd.symm
  obtain ⟨f,hfr,hfs,hfi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range A)
  let k := Module.finrank ℝ S
  change (Fin k → Module.Dual ℝ E) at f
  choose b hb using hfr
  have hbi : Function.Injective b := fun i j eq => hfi.injective (by rw [← hb i, ← hb j, eq])
  let e : Basis (Fin k) ℝ (Module.Dual ℝ E) := Basis.mk hfi (by rw [hfs]; exact hS.ge)
  let C := (Module.evalEquiv ℝ E).trans e.dualBasis.equivFun
  refine ⟨k, ⟨⟨⟨b,hbi⟩,C,?_⟩⟩⟩
  intro x i
  change e.dualBasis.equivFun (Module.evalEquiv ℝ E x) i = _
  rw [Basis.dualBasis_equivFun, Module.evalEquiv_apply, Module.Dual.eval_apply,
    Basis.coe_mk, ← hb i]
  rfl

def coefficient {a : Fin n → E →L[ℝ] ℝ} (B : RowChart a k) (i : Fin n) (j : Fin k) : ℝ :=
  a i (B.chart.symm (Pi.single j 1))

theorem row_expansion {a : Fin n → E →L[ℝ] ℝ} (B : RowChart a k) (i : Fin n) (x : E) :
    a i x = ∑ j, B.chart x j * coefficient B i j := by
  classical
  let L := (a i).toLinearMap.comp B.chart.symm.toLinearMap
  have hl : L (B.chart x) = a i x := by simp [L]
  rw [← hl]
  let v := Pi.basisFun ℝ (Fin k)
  have hs := v.sum_repr (B.chart x)
  nth_rewrite 1 [← hs]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hj : ∀ (z : Coord k), (v.repr z) j = z j := by
    intro z
    exact Pi.basisFun_repr ℝ (Fin k) z j
  rw [hj, map_smul, smul_eq_mul]
  simp [L, v, Pi.basisFun_apply, coefficient]

def BasisSums {a : Fin n → E →L[ℝ] ℝ} (d : Coord n) : Prop :=
  ∀ {k₁ k₂ : ℕ} (B₁ : RowChart a k₁) (B₂ : RowChart a k₂),
    (∑ i, d (B₁.b i)) = ∑ i, d (B₂.b i)

def DilationInvariant (a : Fin n → E →L[ℝ] ℝ) (d : Coord n) : Prop :=
  ∃ L : E ≃ₗ[ℝ] E, ∀ i x, a i (L x) = Real.exp (d i) * a i x

theorem row_exchange {a : Fin n → E →L[ℝ] ℝ} (B : RowChart a k) {i : Fin n} {j : Fin k}
    (hi : i ∉ Set.range B.b) (hc : coefficient B i j ≠ 0) :
    ∃ B' : RowChart a k, ∀ m, B'.b m = if m = j then i else B.b m := by
  classical
  let b' (m : Fin k) := if m = j then i else B.b m
  have hb' : Function.Injective b' := by
    intro m m' h
    by_cases hm : m = j <;> by_cases hm' : m' = j
    · simp [hm,hm']
    · exact False.elim (hi ⟨m', (by simpa [b',hm,hm'] using h.symm)⟩)
    · exact False.elim (hi ⟨m, (by simpa [b',hm,hm'] using h)⟩)
    · exact B.b.injective (by simpa [b',hm,hm'] using h)
  let A := LinearMap.pi (fun m => (a (b' m)).toLinearMap)
  have hker : LinearMap.ker A = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    rw [Submodule.mem_bot]
    have hz (m : Fin k) : a (b' m) x = 0 := congrFun (LinearMap.mem_ker.mp hx) m
    have hkeep (m : Fin k) (h : m ≠ j) : B.chart x m = 0 := by
      rw [B.coord]
      simpa [b',h] using hz m
    have hh : a i x = 0 := by simpa [b'] using hz j
    rw [row_expansion B i x, Finset.sum_eq_single j
      (fun m _ hm => by rw [hkeep m hm, zero_mul]) (by simp)] at hh
    have hj := (mul_eq_zero.mp hh).resolve_right hc
    apply B.chart.injective
    ext m
    rw [map_zero]
    by_cases hm : m = j
    · simpa [hm] using hj
    · exact hkeep m hm
  have hinj := LinearMap.ker_eq_bot.mp hker
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (Coord k) := B.chart.finrank_eq
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj
  exact ⟨⟨⟨b',hb'⟩, LinearEquiv.ofBijective A ⟨hinj,hsurj⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

theorem coefficient_equal_weight {a : Fin n → E →L[ℝ] ℝ} (B : RowChart a k)
    {d : Coord n} (hs : BasisSums (a := a) d) (i : Fin n) (j : Fin k)
    (hc : coefficient B i j ≠ 0) : d i = d (B.b j) := by
  classical
  by_cases hi : i ∈ Set.range B.b
  · obtain ⟨m,rfl⟩ := hi
    have hC : coefficient B (B.b m) j = (Pi.single (M := fun _ : Fin k => ℝ) j 1) m := by
      rw [coefficient, ← B.coord, LinearEquiv.apply_symm_apply]
    by_cases hmm : m = j
    · rw [hmm]
    · exfalso
      apply hc
      simp [hC, Pi.single_eq_of_ne hmm]
  · obtain ⟨B',hB'⟩ := row_exchange B hi hc
    have heq := hs B' B
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
        ← Finset.sum_erase_add _ _ (Finset.mem_univ j)] at heq
    have hsum :
        (∑ m ∈ Finset.univ.erase j, d (B'.b m)) = ∑ m ∈ Finset.univ.erase j, d (B.b m) := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [hB', if_neg (Finset.ne_of_mem_erase hm)]
    rw [hsum, hB', if_pos rfl] at heq
    exact add_left_cancel heq

theorem chartScale_all_rows {a : Fin n → E →L[ℝ] ℝ} (B : RowChart a k)
    {d : Coord n} (hs : BasisSums (a := a) d) (i : Fin n) (x : E) :
    a i (chartScale B d x) = Real.exp (d i) * a i x := by
  rw [row_expansion B i (chartScale B d x), row_expansion B i x, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [chartScale_coord]
  by_cases hc : coefficient B i j = 0
  · simp [hc]
  · rw [coefficient_equal_weight B hs i j hc]
    ring

theorem basisSums_iff_dilationInvariant {a : Fin n → E →L[ℝ] ℝ}
    (ha : RowInjective a) (d : Coord n) :
    BasisSums (a := a) d ↔ DilationInvariant a d := by
  constructor
  · intro hs
    obtain ⟨k,⟨B⟩⟩ := rowChart_exists a ha
    exact ⟨chartScale B d, chartScale_all_rows B hs⟩
  · rintro ⟨L,hL⟩ k₁ k₂ B₁ B₂
    have hdet {k : ℕ} (B : RowChart a k) : LinearMap.det L.toLinearMap = Real.exp (∑ i, d (B.b i)) := by
      have he : L = chartScale B d := by
        ext x
        apply B.chart.injective
        ext i
        rw [chartScale_coord, B.coord, B.coord, hL]
      rw [he, chartScale_det]
    exact Real.exp_injective ((hdet B₁).symm.trans (hdet B₂))

#print axioms basisSums_iff_dilationInvariant
#print axioms row_exchange
#print axioms rowChart_exists
end
end OSP.NayarFull
