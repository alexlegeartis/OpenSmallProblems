import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

open Finset Function
namespace OSP.Pach

/-- A perturbed n-grid counts actual periodic arc lifts, with an absolute error
of at most 2 for the short arc. No wrap-around restriction is imposed. -/
theorem controlled_grid_count {n : ℕ} (hn : 0<n) {T : ℝ} (hT : 2<T)
    (θ : Fin n→ℝ)
    (hθ : ∀ i, |θ i - T*i.val/n| < 1/(n:ℝ))
    {a : ℝ} (Y : Finset (Fin n))
    (hArc : ∀ i ∈ Y, ∃ k : ℤ, a ≤ θ i+k*T ∧ θ i+k*T ≤ a+T/6) :
    (Y.card:ℝ) ≤ (n:ℝ)/6+2 := by
  classical
  let K (i : ↥Y) : ℤ := Classical.choose (hArc i.val i.property)
  let L (i : ↥Y) : ℤ := (i.val.val : ℤ)+K i*(n:ℤ)
  have hLin : Injective L := by
    intro i j hij
    have hL (x : ↥Y) : L x % n = x.val.val := by
      dsimp [L]
      rw [Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast x.val.isLt)
    have he := (hL i).symm.trans ((congrArg (fun z : ℤ => z % n) hij).trans (hL j))
    exact Subtype.ext (Fin.ext (by exact_mod_cast he))
  let Z := Y.attach.image L
  have hC : Z.card=Y.card := by simp [Z,card_image_of_injective _ hLin]
  have hNZ : (0:ℝ)<n := by exact_mod_cast hn
  have hRep (i : ↥Y) : T*(L i:ℤ)/n = T*i.val.val/n + K i*T := by
    dsimp [L]
    push_cast
    field_simp [hNZ.ne']
  have hInt (z : ℤ) (hz : z∈Z) :
      a-1/(n:ℝ) ≤ T*z/n ∧ T*z/n ≤ a+T/6+1/(n:ℝ) := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    rw [hRep]
    have hSpec := Classical.choose_spec (hArc i.val i.property)
    change a ≤ θ i.val+K i*T ∧ θ i.val+K i*T ≤ a+T/6 at hSpec
    have hE := abs_lt.mp (hθ i.val)
    constructor <;> linarith [hSpec.1,hSpec.2,hE.1,hE.2]
  by_cases hZ : Z.Nonempty
  · let zmin := Z.min' hZ
    let zmax := Z.max' hZ
    have hzmi : zmin∈Z := min'_mem ..
    have hzma : zmax∈Z := max'_mem ..
    have hzsub : Z ⊆ Icc zmin zmax := fun z hz =>
      mem_Icc.mpr ⟨min'_le _ _ hz,le_max' _ _ hz⟩
    have hd : zmin≤zmax := (mem_Icc.mp (hzsub hzmi)).2
    have hCard := card_le_card hzsub
    rw [Int.card_Icc] at hCard
    have hNN : 0≤zmax+1-zmin := by omega
    have hCast : (Y.card:ℝ) ≤ (zmax:ℝ)+1-(zmin:ℝ) := by
      rw [hC] at hCard
      have hh : (↑Y.card : ℤ) ≤ (zmax+1-zmin).toNat := by exact_mod_cast hCard
      rw [Int.toNat_of_nonneg hNN] at hh
      exact_mod_cast hh
    have ha := (hInt zmin hzmi).1
    have hb := (hInt zmax hzma).2
    have hh : T*((zmax:ℝ)-(zmin:ℝ)) ≤ T*n/6+2 := by
      have hu : T*(zmax:ℝ)/n - T*(zmin:ℝ)/n ≤ T/6+1/n+1/n := by linarith
      have hu' := mul_le_mul_of_nonneg_right hu hNZ.le
      field_simp [hNZ.ne'] at hu' ⊢
      nlinarith
    have h2 : (zmax:ℝ)-(zmin:ℝ) ≤ (n:ℝ)/6+1 := by
      apply le_of_mul_le_mul_left _ (by linarith : 0<T)
      nlinarith
    linarith
  · have hzero : Z.card=0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hZ)
    rw [hC] at hzero
    rw [hzero]
    push_cast
    positivity

#print axioms controlled_grid_count
end OSP.Pach
