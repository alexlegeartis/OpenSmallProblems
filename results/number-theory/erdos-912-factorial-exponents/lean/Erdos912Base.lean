import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Sqrt
namespace OSP.Erdos912
open scoped ArithmeticFunction.vonMangoldt BigOperators Topology
open Filter Set
noncomputable section

def residues (p : ℕ) (D : Finset ℕ) : ℕ := (D.image (fun d => d%p)).card
def primeLocal (p : ℕ) (D : Finset ℕ) : ℝ :=
  if p.Prime then (1-(residues p D:ℝ)/p)/(1-(1:ℝ)/p)^D.card else 1

def singularSeries (D : Finset ℕ) : ℝ := ∏' p : ℕ, primeLocal p D

def tupleWeight (D : Finset ℕ) (m : ℕ) : ℝ := ∏ d ∈ D, Λ (m+d)

/-- Polylogarithmic-shift restriction of Montgomery–Soundararajan (2004),
    equation (20). The uniformity includes every partial endpoint. -/
def CompactHL : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (A ε : ℝ), 0 < A → 0 < ε → ε < 1/2 →
    ∃ (C : ℝ), 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (x : ℕ), x ≤ N → ∀ D : Finset ℕ, D.card = k →
      (∀ d ∈ D, 1 ≤ d ∧ (d:ℝ) ≤ (Real.log N)^A) →
      |(∑ m ∈ Finset.Icc 1 x, tupleWeight D m) - singularSeries D*x| ≤ C*(N:ℝ)^(1/2+ε)

/-- Gallagher (1976), or Montgomery–Soundararajan (2004), equation (7),
    with unordered k-subsets instead of ordered tuples. -/
def GallagherMean : Prop :=
  ∀ r : ℕ, 0 < r →
    Tendsto (fun N : ℕ => (∑ D ∈ (Finset.Icc 1 N).powersetCard r, singularSeries D)/(N:ℝ)^r)
      atTop (𝓝 (1/(r.factorial:ℝ)))

theorem residues_le (p : ℕ) (hp : 0 < p) (D : Finset ℕ) : residues p D ≤ p := by
  apply le_trans (Finset.card_le_card (t := Finset.range p) ?_)
  · simp
  · intro a ha
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_range.mpr (Nat.mod_lt _ hp)

theorem singular_nonnegative (D : Finset ℕ) : 0 ≤ singularSeries D := by
  unfold singularSeries
  apply tprod_nonneg
  intro p
  by_cases hp : p.Prime
  · have hp1 : (1:ℝ)<(p:ℝ) := by exact_mod_cast hp.one_lt
    have hp0 : (0:ℝ)<(p:ℝ) := zero_lt_one.trans hp1
    have hc : (residues p D:ℝ) ≤ p := by exact_mod_cast residues_le p hp.pos D
    rw [primeLocal,if_pos hp]
    exact div_nonneg (sub_nonneg.mpr ((div_le_one hp0).mpr hc))
      (pow_nonneg (sub_nonneg.mpr ((div_le_one hp0).mpr hp1.le)) _)
  · simp [primeLocal,hp]


def translated (D : Finset ℕ) (a : ℕ) : Finset ℕ := D.image (·+a)

theorem translated_card (D : Finset ℕ) (a : ℕ) : (translated D a).card = D.card := by
  apply Finset.card_image_of_injective
  exact fun u v h => Nat.add_right_cancel h

theorem residues_translated (p : ℕ) (D : Finset ℕ) (a : ℕ) :
    residues p (translated D a) = residues p D := by
  unfold residues translated
  rw [Finset.image_image]
  have he : D.image (fun d => (d+a)%p) = (D.image (fun d => d%p)).image (fun d => (d+a)%p) := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro d _
    simp [Nat.add_mod]
  change (D.image (fun d => (d+a)%p)).card = _
  rw [he]
  apply Finset.card_image_of_injOn
  intro u hu v hv huv
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hv
  have hm : Nat.ModEq p (x%p+a) (y%p+a) := huv
  have hc : Nat.ModEq p (x%p) (y%p) := Nat.ModEq.add_right_cancel' a hm
  simpa [Nat.ModEq] using hc

theorem singular_translate (D : Finset ℕ) (a : ℕ) :
    singularSeries (translated D a) = singularSeries D := by
  unfold singularSeries
  congr 1
  funext p
  simp [primeLocal,translated_card,residues_translated]


def collisionOffsets (D : Finset ℕ) : Finset ℕ := (D ×ˢ D).image (fun p : ℕ×ℕ => p.1-p.2)

theorem card_collisionOffsets (D : Finset ℕ) : (collisionOffsets D).card ≤ D.card^2 := by
  unfold collisionOffsets
  exact Finset.card_image_le.trans_eq (by rw [Finset.card_product,pow_two])

theorem if_noncollision_disjoint (D : Finset ℕ) {h : ℕ} (hn : h ∉ collisionOffsets D) :
    Disjoint D (translated D h) := by
  apply Finset.disjoint_left.mpr
  intro d hd ht
  obtain ⟨t,htD,rfl⟩ := Finset.mem_image.mp ht
  apply hn
  apply Finset.mem_image.mpr
  exact ⟨(t+h,t),Finset.mem_product.mpr ⟨hd,htD⟩,by omega⟩

theorem correlation_weight (D : Finset ℕ) (h m : ℕ) (hn : h ∉ collisionOffsets D) :
    tupleWeight D (m+h) * tupleWeight D m = tupleWeight (D ∪ translated D h) m := by
  unfold tupleWeight
  rw [Finset.prod_union (if_noncollision_disjoint D hn),mul_comm]
  unfold translated
  rw [Finset.prod_image (fun a _ b _ h => Nat.add_right_cancel h)]
  congr 1
  apply Finset.prod_congr rfl
  intro d _
  congr 1
  omega

#print axioms singular_translate
#print axioms correlation_weight

#print axioms singular_nonnegative

theorem uniform_correlation_prefix_from_HL (hl : CompactHL) (r : ℕ) (hr : 0 < r)
    (A ε : ℝ) (hA : 0 < A) (he : 0 < ε) (he' : ε < 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ (D : Finset ℕ), D.card = r → ∀ h : ℕ, h ∉ collisionOffsets D →
        (∀ d ∈ translated (D ∪ translated D h) 1, (d:ℝ) ≤ (Real.log X)^A) →
        ∀ k ≤ X,
          |∑ i ∈ Finset.Icc 1 k, tupleWeight (translated (D ∪ translated D h) 1) i -
            singularSeries (translated (D ∪ translated D h) 1)*k| ≤ C*(X:ℝ)^(1/2+ε) := by
  obtain ⟨C,hC,hHL⟩ := hl (2*r) (by positivity) A ε hA he he'
  refine ⟨C,hC,?_⟩
  filter_upwards [hHL] with X hX
  intro D hD h hnon hrange k hk
  apply hX k hk
  · rw [translated_card,Finset.card_union_of_disjoint (if_noncollision_disjoint D hnon),translated_card,hD,two_mul]
  · intro d hd
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hd
    exact ⟨by omega,hrange _ hd⟩

#print axioms uniform_correlation_prefix_from_HL

end
end OSP.Erdos912

namespace OSP.Erdos912
open scoped BigOperators

noncomputable def phase (x : ℝ) : ℂ := Complex.exp ((2*Real.pi*x:ℝ)*Complex.I)

theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 := by
  unfold phase
  exact Complex.norm_exp_ofReal_mul_I (2*Real.pi*x)

theorem phase_sub (x y : ℝ) :
    phase (x-y) = phase x * star (phase y) := by
  unfold phase
  rw [show (((2*Real.pi*(x-y):ℝ):ℂ)*Complex.I) =
    (((2*Real.pi*x:ℝ):ℂ)*Complex.I) - (((2*Real.pi*y:ℝ):ℂ)*Complex.I) by push_cast; ring]
  rw [sub_eq_add_neg,Complex.exp_add]
  congr 1
  change _ = (starRingEnd ℂ) (Complex.exp _)
  rw [← Complex.exp_conj]
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
  have htwo : (starRingEnd ℂ) (2:ℂ) = 2 := by exact map_ofNat (starRingEnd ℂ) 2
  simp [htwo]

theorem norm_sum_with_prefix_error (b : ℕ → ℝ) (g : ℕ → ℂ) {m n : ℕ} (hmn : m < n)
    {E : ℝ} (hE : 0 ≤ E) (hprefix : ∀ k ≤ n, |∑ i ∈ Finset.range k, b i| ≤ E)
    (hg : ∀ k, ‖g k‖ = 1) :
    ‖∑ i ∈ Finset.Ico m n, g i * (b i:ℂ)‖ ≤
      E * (2+∑ i ∈ Finset.Ico m (n-1), ‖g (i+1)-g i‖) := by
  let p := fun k => ∑ i ∈ Finset.range k, (b i:ℂ)
  have hparts := Finset.sum_Ico_by_parts g (fun i => (b i:ℂ)) hmn
  change (∑ i ∈ Finset.Ico m n, g i*(b i:ℂ)) =
    g (n-1)*p n-g m*p m-(∑ i ∈ Finset.Ico m (n-1), (g (i+1)-g i)*p (i+1)) at hparts
  have hP k (hk : k ≤ n) : ‖p k‖ ≤ E := by
    unfold p
    rw [← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs]
    exact hprefix k hk
  rw [hparts]
  have hmain : ‖g (n-1)*p n-g m*p m‖ ≤ E+E := by
    calc
      _ ≤ ‖g (n-1)*p n‖+‖g m*p m‖ := norm_sub_le _ _
      _ ≤ E+E := by simp only [norm_mul,hg,one_mul]; exact add_le_add (hP n le_rfl) (hP m hmn.le)
  have herr : ‖∑ i ∈ Finset.Ico m (n-1), (g (i+1)-g i)*p (i+1)‖ ≤
      E*(∑ i ∈ Finset.Ico m (n-1), ‖g (i+1)-g i‖) := by
    calc
      _ ≤ ∑ i ∈ Finset.Ico m (n-1), ‖(g (i+1)-g i)*p (i+1)‖ := norm_sum_le _ _
      _ ≤ _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i hi
        have hii : i+1 ≤ n := by have := (Finset.mem_Ico.mp hi).2; omega
        rw [norm_mul,mul_comm E]
        exact mul_le_mul_of_nonneg_left (hP (i+1) hii) (norm_nonneg _)
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ _ := add_le_add hmain herr
    _ = _ := by ring

#print axioms norm_sum_with_prefix_error

theorem phase_add (x y : ℝ) : phase (x+y) = phase x*phase y := by
  unfold phase
  rw [show ((2*Real.pi*(x+y):ℝ):ℂ)*Complex.I =
    ((2*Real.pi*x:ℝ):ℂ)*Complex.I+((2*Real.pi*y:ℝ):ℂ)*Complex.I by push_cast; ring,
    Complex.exp_add]

theorem phase_lipschitz (x y : ℝ) : ‖phase x-phase y‖ ≤ 2*Real.pi*|x-y| := by
  have he : phase x-phase y = (phase (x-y)-1)*phase y := by
    rw [sub_mul,one_mul,← phase_add,sub_add_cancel]
  rw [he,norm_mul,norm_phase,mul_one]
  unfold phase
  rw [mul_comm (((2*Real.pi*(x-y):ℝ):ℂ)) Complex.I,Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  have hn : |Real.sin ((2*Real.pi*(x-y))/2)| ≤ |(2*Real.pi*(x-y))/2| := Real.abs_sin_le_abs
  have heq : 2*|(2*Real.pi*(x-y))/2| = 2*Real.pi*|x-y| := by
    rw [show (2*Real.pi*(x-y))/2 = Real.pi*(x-y) by ring,abs_mul,abs_of_pos Real.pi_pos]
    ring
  linarith only [hn,heq]

theorem phase_variation_bound (F : ℕ → ℝ) (m n : ℕ) (hmn : m ≤ n)
    (hF : MonotoneOn F (Set.Icc m n)) :
    (∑ i ∈ Finset.Ico m n, ‖phase (F (i+1))-phase (F i)‖) ≤ 2*Real.pi*(F n-F m) := by
  calc
    _ ≤ ∑ i ∈ Finset.Ico m n, 2*Real.pi*(F (i+1)-F i) := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hi
      have ha : F i ≤ F (i+1) := hF ⟨hl,hu.le⟩ ⟨by omega,by omega⟩ (by omega)
      simpa only [abs_of_nonneg (sub_nonneg.mpr ha)] using phase_lipschitz (F (i+1)) (F i)
    _ = _ := by rw [← Finset.mul_sum,Finset.sum_Ico_sub F hmn]

#print axioms phase_variation_bound

end OSP.Erdos912

namespace OSP.Erdos912
open scoped BigOperators ArithmeticFunction.vonMangoldt
noncomputable section

theorem sum_prefix_shift (f : ℕ → ℝ) (k : ℕ) :
    (∑ i ∈ Finset.range k, f (i+1)) = ∑ i ∈ Finset.Icc 1 k, f i := by
  rw [Finset.range_eq_Ico,Finset.sum_Ico_add']
  congr 1

theorem normalized_prefix (D : Finset ℕ) (k : ℕ) :
    (∑ i ∈ Finset.range k, (tupleWeight D (i+2)-singularSeries D)) =
      (∑ i ∈ Finset.Icc 1 k, tupleWeight (translated D 1) i)-singularSeries (translated D 1)*k := by
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,singular_translate,mul_comm (k:ℝ)]
  congr 1
  rw [← sum_prefix_shift]
  apply Finset.sum_congr rfl
  intro i _
  unfold tupleWeight translated
  rw [Finset.prod_image (fun a _ b _ h => Nat.add_right_cancel h)]
  apply Finset.prod_congr rfl
  intro d _
  congr 1
  omega

theorem weighted_correlation_from_prefix (D : Finset ℕ) (h m n : ℕ) (hmn : m < n)
    (hD : h ∉ collisionOffsets D) (F : ℕ → ℝ) {E : ℝ} (hE : 0 ≤ E)
    (hHL : ∀ k ≤ n,
      |∑ i ∈ Finset.Icc 1 k, tupleWeight (translated (D ∪ translated D h) 1) i -
        singularSeries (translated (D ∪ translated D h) 1)*k| ≤ E) :
    ‖∑ i ∈ Finset.Ico m n,
      phase (F (i+2+h)-F (i+2)) * ((tupleWeight D (i+2+h)*tupleWeight D (i+2):ℝ):ℂ)‖
    ≤ singularSeries (D ∪ translated D h) * ‖∑ i ∈ Finset.Ico m n, phase (F (i+2+h)-F (i+2))‖ +
      E*(2+∑ i ∈ Finset.Ico m (n-1),
        ‖phase (F (i+1+2+h)-F (i+1+2))-phase (F (i+2+h)-F (i+2))‖) := by
  let U := D ∪ translated D h
  let g := fun i => phase (F (i+2+h)-F (i+2))
  let b := fun i => tupleWeight U (i+2)-singularSeries U
  have hAbel := norm_sum_with_prefix_error b g hmn hE
    (by intro k hk; unfold b; rw [normalized_prefix]; exact hHL k hk) (fun i => norm_phase _)
  have heq : (∑ i ∈ Finset.Ico m n, g i*((tupleWeight D (i+2+h)*tupleWeight D (i+2):ℝ):ℂ)) =
      (∑ i ∈ Finset.Ico m n, g i*(b i:ℂ)) +
      (singularSeries U:ℂ)*(∑ i ∈ Finset.Ico m n, g i) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [correlation_weight D _ _ hD]
    unfold b
    change _ = _
    push_cast
    ring
  change ‖(∑ i ∈ Finset.Ico m n, g i*((tupleWeight D (i+2+h)*tupleWeight D (i+2):ℝ):ℂ))‖ ≤ _
  rw [heq]
  have hs := singular_nonnegative U
  calc
    _ ≤ ‖∑ i ∈ Finset.Ico m n, g i*(b i:ℂ)‖ +
        ‖(singularSeries U:ℂ)*(∑ i ∈ Finset.Ico m n, g i)‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs]
      let c := singularSeries U * ‖∑ i ∈ Finset.Ico m n, g i‖
      have hh := add_le_add hAbel (le_refl c)
      exact hh.trans_eq (add_comm _ c)

#print axioms weighted_correlation_from_prefix

theorem untwisted_window_prefix (D : Finset ℕ) (m n : ℕ) (hmn : m ≤ n)
    {E : ℝ} (hHL : ∀ k ≤ n,
      |∑ i ∈ Finset.Icc 1 k, tupleWeight (translated D 1) i - singularSeries (translated D 1)*k| ≤ E) :
    |(∑ i ∈ Finset.Ico m n, tupleWeight D (i+2))-singularSeries D*((n:ℝ)-m)| ≤ 2*E := by
  let b := fun i => tupleWeight D (i+2)-singularSeries D
  have he : (∑ i ∈ Finset.Ico m n, tupleWeight D (i+2))-singularSeries D*((n:ℝ)-m) =
      ∑ i ∈ Finset.Ico m n, b i := by
    unfold b
    rw [Finset.sum_sub_distrib,Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub hmn]
    ring
  rw [he,Finset.sum_Ico_eq_sub _ hmn]
  have hn := hHL n le_rfl
  have hm := hHL m hmn
  rw [← normalized_prefix] at hn hm
  have h := (abs_sub _ _).trans (add_le_add hn hm)
  exact h.trans_eq (by ring)
#print axioms untwisted_window_prefix

end
end OSP.Erdos912

namespace OSP.Erdos912
open Set
noncomputable section

def recipDiff (D h x : ℝ) := D*((x+h)⁻¹-x⁻¹)
def recipSlope (D h x : ℝ) := D*h*x⁻¹*(x+h)⁻¹*(x⁻¹+(x+h)⁻¹)

theorem deriv_recipDiff (D h : ℝ) {x : ℝ} (hx : 0 < x) (hh : 0 ≤ h) :
    HasDerivAt (recipDiff D h) (recipSlope D h x) x := by
  have hxh : 0 < x+h := add_pos_of_pos_of_nonneg hx hh
  have h₁ := ((hasDerivAt_id x).add_const h).inv hxh.ne'
  have h₂ := (hasDerivAt_id x).inv hx.ne'
  have d := (h₁.sub h₂).const_mul D
  have he : recipSlope D h x = D*((-1)/((x+h)^2) - (-1)/(x^2)) := by
    unfold recipSlope
    field_simp
    ring
  rw [he]
  exact d

theorem recipSlope_sandwich {D h x U V : ℝ} (hD : 0 < D) (hh : 0 < h) (hU : 0 < U)
    (hx : U ≤ x) (hy : x+h ≤ V) :
    2*D*h/V^3 ≤ recipSlope D h x ∧ recipSlope D h x ≤ 2*D*h/U^3 := by
  have hx' := hU.trans_le hx
  have hy' : 0 < x+h := by positivity
  have hV := hy'.trans_le hy
  have h₁' : V⁻¹ ≤ x⁻¹ := inv_anti₀ hx' (by linarith)
  have h₂ : V⁻¹ ≤ (x+h)⁻¹ := inv_anti₀ hy' hy
  have h₃ : x⁻¹ ≤ U⁻¹ := inv_anti₀ hU hx
  have h₄ : (x+h)⁻¹ ≤ U⁻¹ := inv_anti₀ hU (by linarith)
  have hV0 : 0 ≤ V⁻¹ := inv_nonneg.mpr hV.le
  have hX0 : 0 ≤ x⁻¹ := inv_nonneg.mpr hx'.le
  have hY0 : 0 ≤ (x+h)⁻¹ := inv_nonneg.mpr hy'.le
  have hU0 : 0 ≤ U⁻¹ := inv_nonneg.mpr hU.le
  constructor
  · have hh1 := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h₁' (mul_nonneg hD.le hh.le)) h₂ hV0
        (mul_nonneg (mul_nonneg hD.le hh.le) hX0)) (add_le_add h₁' h₂) (add_nonneg hV0 hV0)
        (mul_nonneg (mul_nonneg (mul_nonneg hD.le hh.le) hX0) hY0)
    calc
      _ = D*h*V⁻¹*V⁻¹*(V⁻¹+V⁻¹) := by field_simp; ring
      _ ≤ _ := hh1
  · have hh1 := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h₃ (mul_nonneg hD.le hh.le)) h₄ hY0
        (mul_nonneg (mul_nonneg hD.le hh.le) hU0)) (add_le_add h₃ h₄) (add_nonneg hX0 hY0)
        (mul_nonneg (mul_nonneg (mul_nonneg hD.le hh.le) hU0) hU0)
    calc
      _ ≤ _ := hh1
      _ = 2*D*h/U^3 := by field_simp; ring

theorem recipSlope_antitone {D h : ℝ} (hD : 0 ≤ D) (hh : 0 ≤ h) :
    AntitoneOn (recipSlope D h) (Ioi 0) := by
  intro x hx y hy hxy
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  have h₁ := inv_anti₀ hx' hxy
  have h₂ := inv_anti₀ (add_pos_of_pos_of_nonneg hx' hh) (show x+h ≤ y+h by linarith)
  have hX0 : 0 ≤ x⁻¹ := inv_nonneg.mpr hx'.le
  have hY0 : 0 ≤ y⁻¹ := inv_nonneg.mpr hy'.le
  have hhX : 0 ≤ (x+h)⁻¹ := inv_nonneg.mpr (by linarith)
  have hhY : 0 ≤ (y+h)⁻¹ := inv_nonneg.mpr (by linarith)
  exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (mul_nonneg hD hh)) h₂ hhY
        (mul_nonneg (mul_nonneg hD hh) hX0)) (add_le_add h₁ h₂) (add_nonneg hY0 hhY)
        (mul_nonneg (mul_nonneg (mul_nonneg hD hh) hX0) hhX)

#print axioms deriv_recipDiff
#print axioms recipSlope_sandwich
#print axioms recipSlope_antitone

theorem recipDiff_increasing_and_difference {D h U V : ℝ}
    (hD : 0 < D) (hh : 0 < h) (hU : 0 < U) :
    MonotoneOn (recipDiff D h) (Icc U V) ∧
    ∀ x ∈ Icc U V, ∀ y ∈ Icc U V, x ≤ y →
      recipDiff D h y-recipDiff D h x ≤ (2*D*h/U^3)*(y-x) := by
  let B := 2*D*h/U^3
  have hh0 (x : ℝ) (hx : x ∈ Icc U V) : 0 < x := hU.trans_le hx.1
  have hd (x : ℝ) (hx : x ∈ Icc U V) := deriv_recipDiff D h (hh0 x hx) hh.le
  have hc : ContinuousOn (recipDiff D h) (Icc U V) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hder (x : ℝ) (hx : x ∈ Icc U V) :
      0 ≤ recipSlope D h x ∧ recipSlope D h x ≤ B := by
    have he := recipSlope_sandwich hD hh hU hx.1 (show x+h ≤ V+h by linarith only [hx.2])
    have hv : 0 < V := hU.trans_le (hx.1.trans hx.2)
    exact ⟨(by positivity : 0 ≤ 2*D*h/(V+h)^3).trans he.1,he.2⟩
  constructor
  · apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc U V) hc
    · intro x hx
      exact (hd x (interior_subset hx)).hasDerivWithinAt
    · intro x hx
      exact (hder x (interior_subset hx)).1
  · have hbD (x : ℝ) (hx : x ∈ Icc U V) : HasDerivAt (fun z => B*z-recipDiff D h z) (B-recipSlope D h x) x := by
      change HasDerivAt ((fun z : ℝ => B*z) - recipDiff D h) (B-recipSlope D h x) x
      simpa only [id_eq,mul_one] using ((hasDerivAt_id x).const_mul B).sub (hd x hx)
    have hbMono : MonotoneOn (fun z => B*z-recipDiff D h z) (Icc U V) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc U V)
        (fun x hx => (hbD x hx).continuousAt.continuousWithinAt)
      · intro x hx
        exact (hbD x (interior_subset hx)).hasDerivWithinAt
      · intro x hx
        exact sub_nonneg.mpr ((hder x (interior_subset hx)).2)
    intro x hx y hy hxy
    have h := hbMono hx hy hxy
    dsimp at h
    linarith only [h]
#print axioms recipDiff_increasing_and_difference

end
end OSP.Erdos912

namespace OSP.Erdos912
open Set
open scoped BigOperators

/-- Classical Kuzmin–Landau first-derivative bound, restricted to increasing
    positive phase with derivative below 1/2. The derivative itself is decreasing. -/
def FirstDerivativeSum : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧
    ∀ (f d : ℝ → ℝ) (m n : ℕ) (lam : ℝ), m < n → 0 < lam →
      (∀ x ∈ Icc (m:ℝ) (n:ℝ), HasDerivAt f (d x) x) →
      AntitoneOn d (Icc (m:ℝ) (n:ℝ)) →
      (∀ x ∈ Icc (m:ℝ) (n:ℝ), d x ∈ Icc lam (1/2)) →
      ‖∑ i ∈ Finset.Ico m n, phase (f i)‖ ≤ K/lam

theorem KL_reciprocal (H : FirstDerivativeSum) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (D h : ℝ) (m n : ℕ),
      0 < D → 0 < h → 0 < m → m < n →
      2*D*h/(m:ℝ)^3 ≤ 1/2 →
      ‖∑ i ∈ Finset.Ico m n, phase (recipDiff D h i)‖ ≤ K*(n+h)^3/(2*D*h) := by
  obtain ⟨K,hK,h⟩ := H
  refine ⟨K,hK,?_⟩
  intro D a m n hD ha hm hmn hbound
  have hm0 : (0:ℝ)<m := by exact_mod_cast hm
  let v := (n:ℝ)+a
  let q := 2*D*a/v^3
  have hq : 0 < q := by dsimp [q,v]; positivity
  have H₀ := h (recipDiff D a) (recipSlope D a) m n q hmn hq
    (fun x hx => deriv_recipDiff _ _ (hm0.trans_le hx.1) ha.le)
    ((recipSlope_antitone hD.le ha.le).mono fun x hx => hm0.trans_le hx.1)
    (by
      intro x hx
      have hs := recipSlope_sandwich hD ha hm0 hx.1 (show x+a ≤ v by dsimp [v]; linarith only [hx.2])
      exact ⟨hs.1,hs.2.trans hbound⟩)
  apply H₀.trans_eq
  dsimp [q,v]
  field_simp

#print axioms KL_reciprocal
end OSP.Erdos912

namespace OSP.Erdos912
open Set
open scoped BigOperators
noncomputable section

theorem true_reciprocal_correlation (H : FirstDerivativeSum) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (D : Finset ℕ) (h m n : ℕ) (T E : ℝ),
      m < n → 0 < h → h ∉ collisionOffsets D → 0 < T → 0 ≤ E →
      2*T*h/((m+2:ℕ):ℝ)^3 ≤ 1/2 →
      (∀ k ≤ n, |∑ i ∈ Finset.Icc 1 k, tupleWeight (translated (D ∪ translated D h) 1) i -
        singularSeries (translated (D ∪ translated D h) 1)*k| ≤ E) →
      ‖∑ i ∈ Finset.Ico m n, phase (T/(i+2+h:ℕ)-T/(i+2:ℕ)) *
          ((tupleWeight D (i+2+h)*tupleWeight D (i+2):ℝ):ℂ)‖ ≤
      singularSeries (D ∪ translated D h) * (K*((n+2:ℕ)+(h:ℝ))^3/(2*T*h)) +
      E*(2+2*Real.pi*(2*T*h/((m+2:ℕ):ℝ)^3)*((n:ℝ)-m)) := by
  obtain ⟨K,hK,hKL⟩ := KL_reciprocal H
  refine ⟨K,hK,?_⟩
  intro D h m n T E hmn hh hn hT hE hup hHL
  let R := recipDiff T h
  let G := fun i : ℕ => R (i+2:ℕ)
  have hg (i : ℕ) : T/(i+2+h:ℕ)-T/(i+2:ℕ) = G i := by
    unfold G R recipDiff
    push_cast
    ring
  have hKbound :
    ‖∑ i ∈ Finset.Ico m n, phase (G i)‖ ≤ K*((n+2:ℕ)+(h:ℝ))^3/(2*T*h) := by
    dsimp [G,R]
    rw [Finset.sum_Ico_add' (fun i : ℕ => phase (recipDiff T h i))]
    exact hKL T h (m+2) (n+2) hT (by exact_mod_cast hh) (by omega) (by omega) hup
  have hm0 : (0:ℝ)<(m+2:ℕ) := by positivity
  have Hrec := recipDiff_increasing_and_difference hT (show (0:ℝ)<h by exact_mod_cast hh)
    (V := (n+2:ℕ)) hm0
  have hmem (i : ℕ) (hi : i ∈ Icc m n) : ((i+2:ℕ):ℝ) ∈ Icc (((m+2:ℕ):ℝ)) (((n+2:ℕ):ℝ)) := by
    constructor <;> exact_mod_cast (by have := hi.1; have := hi.2; omega)
  have hMon : MonotoneOn G (Icc m (n-1)) := by
    intro i hi j hj hij
    exact Hrec.1 (hmem i ⟨hi.1,hi.2.trans (Nat.sub_le _ _)⟩)
      (hmem j ⟨hj.1,hj.2.trans (Nat.sub_le _ _)⟩) (by exact_mod_cast (show i+2 ≤ j+2 by omega))
  have hnm : m ≤ n-1 := by omega
  have hvar := phase_variation_bound G m (n-1) hnm hMon
  have hd := Hrec.2 ((m+2:ℕ):ℝ) (hmem m ⟨le_rfl,hmn.le⟩) (((n-1+2:ℕ):ℝ))
    (hmem (n-1) ⟨hnm,Nat.sub_le _ _⟩) (by exact_mod_cast (show m+2 ≤ n-1+2 by omega))
  have hdn : (((n-1+2:ℕ):ℝ))-((m+2:ℕ):ℝ) ≤ (n:ℝ)-m := by
    push_cast
    have ht : (((n-1:ℕ):ℝ)) ≤ n := by exact_mod_cast Nat.sub_le n 1
    linarith only [ht]
  have hv : (∑ i ∈ Finset.Ico m (n-1), ‖phase (G (i+1))-phase (G i)‖) ≤
      2*Real.pi*(2*T*h/((m+2:ℕ):ℝ)^3)*((n:ℝ)-m) := by
    apply hvar.trans
    have ht := hd.trans (mul_le_mul_of_nonneg_left hdn (by positivity : 0 ≤ 2*T*h/((m+2:ℕ):ℝ)^3))
    have ht' := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*Real.pi)
    convert ht' using 1 <;> ring
  have hMain := weighted_correlation_from_prefix D h m n hmn hn (fun i => T/(i:ℝ)) hE hHL
  simp only [hg] at hMain ⊢
  exact hMain.trans (add_le_add (mul_le_mul_of_nonneg_left hKbound (singular_nonnegative _))
    (mul_le_mul_of_nonneg_left (add_le_add (le_refl (2:ℝ)) hv) hE))

#print axioms true_reciprocal_correlation
end
end OSP.Erdos912

namespace OSP.Erdos912
open Finset
open scoped BigOperators

def shiftCorr (a : ℕ → ℂ) (n h : ℕ) : ℂ :=
    ∑ i ∈ Finset.range n, a (i+h)*star (a i)

/-- Classical Weyl–van der Corput finite differencing inequality
    in its unweighted-lag relaxation. Inputs are zero outside the first n indices. -/
def WeylVdCInput : Prop :=
  ∀ (a : ℕ → ℂ) (n J : ℕ), 0 < J →
    (∀ i ≥ n, a i = 0) →
    ‖∑ i ∈ Finset.range n, a i‖^2 ≤
      ((n:ℝ)+J)/J * ((∑ i ∈ Finset.range n, ‖a i‖^2) +
        2*∑ h ∈ Finset.Ico 1 J, ‖shiftCorr a n h‖)

theorem cutoff_bound (u : ℕ → ℝ) (J H : ℕ) (bad : Finset ℕ) {T Q : ℝ}
    (hT : 0 ≤ T) (hQ : 0 ≤ Q)
    (h0 : ∀ i ∈ Finset.Ico 1 J, u i ≤ T)
    (h1 : ∀ i ∈ Finset.Ico 1 J, H ≤ i → i ∉ bad → u i ≤ Q) :
    (∑ i ∈ Finset.Ico 1 J, u i) ≤ ((H:ℝ)+bad.card)*T + J*Q := by
  let A := Finset.Ico 1 J
  let ex := Finset.range H ∪ bad
  have hh (i : ℕ) (hi : i ∈ A) : u i ≤ if i ∈ ex then T else Q := by
    split
    · exact h0 i hi
    · rename_i h
      simp only [ex,Finset.mem_union,Finset.mem_range,not_or,not_lt] at h
      exact h1 i hi h.1 h.2
  have he : (A.filter (· ∈ ex)).card ≤ H+bad.card := by
    apply (Finset.card_le_card (show A.filter (· ∈ ex) ⊆ ex from fun i hi => (Finset.mem_filter.mp hi).2)).trans
    exact (Finset.card_union_le _ _).trans_eq (by rw [Finset.card_range])
  have hg : (A.filter (· ∉ ex)).card ≤ J := by
    apply (Finset.card_le_card (Finset.filter_subset _ _)).trans
    rw [Nat.card_Ico]
    exact Nat.sub_le _ _
  calc
    _ ≤ ∑ i ∈ A, if i ∈ ex then T else Q := Finset.sum_le_sum hh
    _ = ((A.filter (· ∈ ex)).card:ℝ)*T+((A.filter (· ∉ ex)).card:ℝ)*Q := by
      rw [Finset.sum_ite]
      simp [nsmul_eq_mul]
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_right (by exact_mod_cast he) hT)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hg) hQ)

theorem weyl_with_cutoff (HvdC : WeylVdCInput) (a : ℕ → ℂ) (n J H : ℕ) (bad : Finset ℕ)
    (hJ : 0 < J) (hs : ∀ i ≥ n, a i = 0) {t T Q : ℝ}
    (hT : 0 ≤ T) (hQ : 0 ≤ Q) (hd : (∑ i ∈ Finset.range n, ‖a i‖^2) ≤ t)
    (h0 : ∀ i ∈ Finset.Ico 1 J, ‖shiftCorr a n i‖ ≤ T)
    (h1 : ∀ i ∈ Finset.Ico 1 J, H ≤ i → i ∉ bad → ‖shiftCorr a n i‖ ≤ Q) :
    ‖∑ i ∈ Finset.range n, a i‖^2 ≤
      ((n:ℝ)+J)/J*(t+2*(((H:ℝ)+bad.card)*T+J*Q)) := by
  apply (HvdC a n J hJ hs).trans
  gcongr
  exact cutoff_bound _ _ _ _ hT hQ h0 h1

#print axioms weyl_with_cutoff
end OSP.Erdos912

namespace OSP.Erdos912
open scoped BigOperators
noncomputable section

def windowSequence (D : Finset ℕ) (m n : ℕ) (T : ℝ) (i : ℕ) : ℂ :=
  if m ≤ i ∧ i < n then phase (T/(i+2:ℕ))*(tupleWeight D (i+2):ℂ) else 0

theorem windowSequence_support (D : Finset ℕ) (m n : ℕ) (T : ℝ) :
    ∀ i ≥ n, windowSequence D m n T i = 0 := by
  intro i hi
  unfold windowSequence
  rw [if_neg (fun h => (not_lt_of_ge hi) h.2)]

theorem window_sum (D : Finset ℕ) (m n : ℕ) (T : ℝ) :
    (∑ i ∈ Finset.range n, windowSequence D m n T i) =
      ∑ i ∈ Finset.Ico m n, phase (T/(i+2:ℕ))*(tupleWeight D (i+2):ℂ) := by
  unfold windowSequence
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]
  omega

theorem window_shiftCorr (D : Finset ℕ) (m n h : ℕ) (T : ℝ) :
    shiftCorr (windowSequence D m n T) n h =
      ∑ i ∈ Finset.Ico m (n-h), phase (T/(i+2+h:ℕ)-T/(i+2:ℕ))*
        ((tupleWeight D (i+2+h)*tupleWeight D (i+2):ℝ):ℂ) := by
  let f := fun i : ℕ => phase (T/(i+2+h:ℕ)-T/(i+2:ℕ))*
        ((tupleWeight D (i+2+h)*tupleWeight D (i+2):ℝ):ℂ)
  have he i : windowSequence D m n T (i+h)*star (windowSequence D m n T i) =
      if m ≤ i ∧ i < n-h then f i else 0 := by
    by_cases hin : m ≤ i ∧ i < n-h
    · have h0 : m ≤ i ∧ i < n := ⟨hin.1,by omega⟩
      have h1 : m ≤ i+h ∧ i+h < n := ⟨by omega,by omega⟩
      rw [windowSequence,windowSequence,if_pos h1,if_pos h0,if_pos hin]
      unfold f
      rw [phase_sub]
      push_cast
      simp only [star_mul',Complex.star_def,Complex.conj_ofReal]
      have hidx : i+h+2=i+2+h := by omega
      rw [hidx]
      ring
    · rw [if_neg hin]
      by_cases h0 : m ≤ i ∧ i < n
      · have h1 : ¬ (m ≤ i+h ∧ i+h < n) := by
          rintro ⟨_,hi⟩
          exact hin ⟨h0.1,by omega⟩
        rw [windowSequence,if_neg h1,zero_mul]
      · rw [show windowSequence D m n T i = 0 from if_neg h0,star_zero,mul_zero]
  unfold shiftCorr
  simp_rw [he]
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]
  omega

#print axioms window_shiftCorr

theorem window_amplitude (D : Finset ℕ) (m n : ℕ) (T W : ℝ) (hW : 0 ≤ W)
    (h : ∀ i ∈ Finset.Ico m n, tupleWeight D (i+2) ≤ W) :
    ∀ i, ‖windowSequence D m n T i‖ ≤ W := by
  intro i
  unfold windowSequence
  split
  · rename_i hi
    have h0 : 0 ≤ tupleWeight D (i+2) := Finset.prod_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    rw [norm_mul,norm_phase,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h0]
    exact h i (Finset.mem_Ico.mpr hi)
  · simpa using hW

theorem window_crude (D : Finset ℕ) (m n : ℕ) (T W : ℝ) (hW : 0 ≤ W)
    (h : ∀ i ∈ Finset.Ico m n, tupleWeight D (i+2) ≤ W) :
    (∑ i ∈ Finset.range n, ‖windowSequence D m n T i‖^2) ≤ n*W^2 ∧
      ∀ l, ‖shiftCorr (windowSequence D m n T) n l‖ ≤ n*W^2 := by
  have hB := window_amplitude D m n T W hW h
  constructor
  · apply (Finset.sum_le_sum (s := Finset.range n) (g := fun _ => W^2)
      fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hB i) _).trans_eq
    simp
  · intro l
    unfold shiftCorr
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _i ∈ Finset.range n, W^2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul,norm_star,pow_two]
        exact mul_le_mul (hB _) (hB _) (norm_nonneg _) hW
      _ = _ := by simp

#print axioms window_crude


theorem weighted_window_cancellation_finite (HvdC : WeylVdCInput) (HKL : FirstDerivativeSum) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (D : Finset ℕ) (m n J H : ℕ) (T W S E : ℝ),
        0 < J → 0 < H → 0 < T → 0 ≤ W → 0 ≤ S → 0 ≤ E →
        2*T*J/((m+2:ℕ):ℝ)^3 ≤ 1/2 →
        (∀ i ∈ Finset.Ico m n, tupleWeight D (i+2) ≤ W) →
        (∀ h ∈ Finset.Ico 1 J, h ∉ collisionOffsets D → singularSeries (D ∪ translated D h) ≤ S) →
        (∀ h ∈ Finset.Ico 1 J, h ∉ collisionOffsets D → ∀ k ≤ n,
          |∑ i ∈ Finset.Icc 1 k, tupleWeight (translated (D ∪ translated D h) 1) i -
            singularSeries (translated (D ∪ translated D h) 1)*k| ≤ E) →
        let Q := S*(K*((n+2:ℕ):ℝ)^3/(2*T*H)) +
          E*(2+2*Real.pi*(2*T*J/((m+2:ℕ):ℝ)^3)*n)
        ‖∑ i ∈ Finset.Ico m n, phase (T/(i+2:ℕ))*(tupleWeight D (i+2):ℂ)‖^2 ≤
          ((n:ℝ)+J)/J * (n*W^2+2*(((H:ℝ)+D.card^2)*(n*W^2)+J*Q)) := by
  obtain ⟨K,hK,hcorr⟩ := true_reciprocal_correlation HKL
  refine ⟨K,hK,?_⟩
  intro D m n J H T W S E hJ hH hT hW hS hE hup hw hs hp
  let a := windowSequence D m n T
  let Q := S*(K*((n+2:ℕ):ℝ)^3/(2*T*H))+E*(2+2*Real.pi*(2*T*J/((m+2:ℕ):ℝ)^3)*n)
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hn0 : 0 ≤ (n:ℝ)*W^2 := by positivity
  have hB := window_crude D m n T W hW hw
  have hgood (h : ℕ) (hj : h ∈ Finset.Ico 1 J) (hHh : H ≤ h) (hbad : h ∉ collisionOffsets D) :
      ‖shiftCorr a n h‖ ≤ Q := by
    unfold a
    rw [window_shiftCorr]
    by_cases hmn : m < n-h
    · have hJ' : (h:ℝ)≤J := by exact_mod_cast (Finset.mem_Ico.mp hj).2.le
      have hH' : (H:ℝ)≤h := by exact_mod_cast hHh
      have hh0 : 0 < h := hH.trans_le hHh
      have hH0 : (0:ℝ)<H := by exact_mod_cast hH
      have hnH : h ≤ n := by omega
      have hlen : ((n-h:ℕ):ℝ)-(m:ℝ) ≤ n := by
        have hl : ((n-h:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n h
        linarith only [hl,Nat.cast_nonneg (α := ℝ) m]
      have hlen0 : 0 ≤ ((n-h:ℕ):ℝ)-(m:ℝ) := sub_nonneg.mpr (by exact_mod_cast hmn.le)
      have hpart : 2*T*h/((m+2:ℕ):ℝ)^3 ≤ 2*T*J/((m+2:ℕ):ℝ)^3 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hJ' (by positivity)) (by positivity)
      apply (hcorr D h m (n-h) T E hmn hh0 hbad hT hE (hpart.trans hup)
        (fun k hk => hp h hj hbad k (hk.trans (Nat.sub_le _ _)))).trans
      unfold Q
      apply add_le_add
      · have he : ((n-h+2:ℕ):ℝ)+(h:ℝ) = ((n+2:ℕ):ℝ) := by
          rw [← Nat.cast_add]
          congr 1
          omega
        rw [he]
        apply mul_le_mul (hs h hj hbad)
          (div_le_div_of_nonneg_left (by positivity)
            (by positivity : 0 < 2*T*(H:ℝ)) (mul_le_mul_of_nonneg_left hH' (by positivity)))
          (by positivity) hS
      · apply mul_le_mul_of_nonneg_left (add_le_add (le_refl (2:ℝ)) ?_) hE
        exact mul_le_mul (mul_le_mul_of_nonneg_left hpart (by positivity)) hlen hlen0 (by positivity)
    · rw [Finset.Ico_eq_empty_of_le (le_of_not_gt hmn),Finset.sum_empty,norm_zero]
      exact hQ
  rw [← window_sum]
  apply (weyl_with_cutoff HvdC a n J H (collisionOffsets D) hJ (windowSequence_support D m n T)
    hn0 hQ hB.1 (fun i _ => hB.2 i) hgood).trans
  have hc : ((collisionOffsets D).card:ℝ) ≤ (D.card:ℝ)^2 := by exact_mod_cast card_collisionOffsets D
  gcongr

#print axioms weighted_window_cancellation_finite

end
end OSP.Erdos912

namespace OSP.Erdos912
open Filter Asymptotics
open scoped Topology

noncomputable def la (n : ℕ) : ℝ := Real.log n
noncomputable def xa (n : ℕ) : ℝ := Real.sqrt ((n:ℝ)*la n)

theorem la_tends : Tendsto la atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem xa_eventually : ∀ᶠ n : ℕ in atTop, 1 ≤ la n ∧ 0 < xa n ∧
    xa n ^ 2 = (n:ℝ)*la n ∧ (n:ℝ)^(1/2:ℝ) ≤ xa n := by
  filter_upwards [la_tends.eventually_ge_atTop 1,eventually_ge_atTop 3] with n hl hn
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hp := mul_pos hn' (zero_lt_one.trans_le hl)
  refine ⟨hl,Real.sqrt_pos.mpr hp, Real.sq_sqrt hp.le,?_⟩
  unfold xa
  rw [← Real.sqrt_eq_rpow]
  exact Real.sqrt_le_sqrt (le_mul_of_one_le_right hn'.le hl)

theorem logpow_negligible (k s : ℝ) (hs : 0 < s) :
    Tendsto (fun n : ℕ => la n ^ k / xa n ^ s) atTop (𝓝 0) := by
  have hs0 : 0 < s/2 := by positivity
  have ht := (isLittleO_log_rpow_rpow_atTop k hs0).tendsto_div_nhds_zero
  have hn := ht.comp (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  apply squeeze_zero' _ _ hn
  · filter_upwards [xa_eventually] with n h
    exact div_nonneg (Real.rpow_nonneg (zero_le_one.trans h.1) _) (Real.rpow_nonneg h.2.1.le _)
  · filter_upwards [xa_eventually,eventually_ge_atTop 3] with n h hn'
    have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have hpow : (n:ℝ)^(s/2) ≤ xa n ^ s := by
      rw [show s/2 = (1/2)*s by ring, Real.rpow_mul hn0.le]
      exact Real.rpow_le_rpow (Real.rpow_nonneg hn0.le _) h.2.2.2 hs.le
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg (zero_le_one.trans h.1) _)
      (Real.rpow_pos_of_pos hn0 _) hpow

theorem xa_tends : Tendsto xa atTop atTop := by
  apply tendsto_atTop_mono' _ _ ((tendsto_rpow_atTop (by norm_num : 0<(1/2:ℝ))).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop))
  filter_upwards [xa_eventually] with n h
  exact h.2.2.2

#print axioms logpow_negligible
end OSP.Erdos912

namespace OSP.Erdos912
open Filter Set
open scoped BigOperators Topology
noncomputable section

def ell (n : ℕ) : ℕ := ⌈la n⌉₊

theorem ell_compare : ∀ᶠ n : ℕ in atTop, la n ≤ (ell n:ℝ) ∧ (ell n:ℝ) ≤ 2*la n := by
  filter_upwards [xa_eventually] with n hn
  refine ⟨Nat.le_ceil _,?_⟩
  have hc := Nat.ceil_lt_add_one (zero_le_one.trans hn.1)
  unfold ell
  linarith only [hc,hn.1]

theorem log_xa_bounds : ∀ᶠ n : ℕ in atTop, la n/2 ≤ Real.log (xa n) ∧ Real.log (xa n) ≤ la n := by
  filter_upwards [xa_eventually,eventually_ge_atTop 3] with n hn hn3
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hL : 0 < la n := zero_lt_one.trans_le hn.1
  have hu : la n ≤ (n:ℝ) := (Real.log_le_sub_one_of_pos hn0).trans (by linarith)
  have hl' := Real.log_nonneg hn.1
  have hu' : Real.log (la n) ≤ la n := Real.log_le_log hL hu
  unfold xa
  rw [Real.sqrt_eq_rpow,Real.log_rpow (mul_pos hn0 hL),Real.log_mul hn0.ne' hL.ne']
  change la n/2 ≤ (1/2)*(la n+Real.log (la n)) ∧ (1/2)*(la n+Real.log (la n)) ≤ la n
  constructor <;> linarith

theorem X_dominates_ell (P : ℕ) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, A*((ell n:ℝ)^P) ≤ xa n := by
  have h := (logpow_negligible (P:ℝ) 1 (by norm_num)).eventually_lt
    tendsto_const_nhds (show (0:ℝ)<1/(|A| *2^P+1) by positivity)
  filter_upwards [h,ell_compare,xa_eventually] with n h₀ he hx
  have hn := hx.2.1
  have hL := zero_le_one.trans hx.1
  have hp : (ell n:ℝ)^P ≤ (2*la n)^P := pow_le_pow_left₀ (Nat.cast_nonneg _) he.2 _
  have ha : A ≤ |A| := le_abs_self _
  have hM : 0 < |A| *2^P+1 := by positivity
  rw [Real.rpow_one,Real.rpow_natCast] at h₀
  have h₁ := (div_lt_iff₀ hn).1 h₀
  have h₂ : (|A| *2^P+1) * la n ^ P ≤ xa n := by
    rw [one_div_mul_eq_div] at h₁
    exact ((lt_div_iff₀ hM).1 h₁).le.trans_eq' (mul_comm _ _)
  calc
    _ ≤ |A| *(ell n:ℝ)^P := mul_le_mul_of_nonneg_right ha (by positivity)
    _ ≤ |A| *(2*la n)^P := mul_le_mul_of_nonneg_left hp (abs_nonneg _)
    _ = (|A| *2^P)*la n^P := by rw [mul_pow,mul_assoc]
    _ ≤ _ := (mul_le_mul_of_nonneg_right (by linarith : |A| *2^P ≤ |A| *2^P+1) (by positivity)).trans h₂

#print axioms X_dominates_ell
end
end OSP.Erdos912

namespace OSP.Erdos912
open Filter
open scoped Topology
noncomputable section

def ambient (C : ℝ) (n : ℕ) : ℕ := ⌈(C+10)*xa n⌉₊

theorem ambient_estimates (C : ℝ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, (C+10)*xa n ≤ (ambient C n:ℝ) ∧
      (ambient C n:ℝ) ≤ (C+11)*xa n ∧
      la n/2 ≤ Real.log (ambient C n) ∧ Real.log (2*(ambient C n:ℝ)) ≤ 2*la n ∧
      3 ≤ ambient C n := by
  filter_upwards [xa_eventually,log_xa_bounds,xa_tends.eventually_ge_atTop 3,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2*(C+11))] with n hX hlog hX3 hn
  let Y := ambient C n
  have h0 : 0 ≤ (C+10)*xa n := by positivity
  have hl : (C+10)*xa n ≤ (Y:ℝ) := Nat.le_ceil _
  have hu : (Y:ℝ) ≤ (C+11)*xa n := by
    have hh := Nat.ceil_lt_add_one h0
    change (Y:ℝ) < (C+10)*xa n+1 at hh
    linarith only [hh,hX3]
  have hxY : xa n ≤ (Y:ℝ) := (le_mul_of_one_le_left hX.2.1.le (by linarith)).trans hl
  have hn0 : (0:ℝ)<n := by linarith only [hn,hC]
  have hxn : xa n ≤ (n:ℝ) := by
    apply (sq_le_sq₀ hX.2.1.le hn0.le).1
    rw [hX.2.2.1,pow_two]
    exact mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hn0).trans (by linarith)) hn0.le
  have hY2 : 2*(Y:ℝ) ≤ (n:ℝ)^2 := by
    calc
      _ ≤ 2*((C+11)*(n:ℝ)) := by gcongr; exact hu.trans (by gcongr)
      _ = (2*(C+11))*(n:ℝ) := by ring
      _ ≤ _ := by rw [pow_two]; gcongr
  refine ⟨hl,hu,hlog.1.trans (Real.log_le_log hX.2.1 hxY),?_,?_⟩
  · have hY0 : (0:ℝ)<Y := hX.2.1.trans_le hxY
    have hh := Real.log_le_log (show 0<2*(Y:ℝ) by positivity) hY2
    rw [Real.log_pow] at hh
    exact hh
  · exact_mod_cast hX3.trans hxY

theorem ambient_tends (C : ℝ) (hC : 0<C) : Tendsto (ambient C) atTop atTop := by
  apply tendsto_atTop.2
  intro N
  filter_upwards [ambient_estimates C hC, xa_tends.eventually_ge_atTop (N:ℝ)] with n hn hnx
  have hfx : (N:ℝ) ≤ ((ambient C n):ℝ) := hnx.trans ((le_mul_of_one_le_left (Nat.cast_nonneg N |>.trans hnx) (by linarith)).trans hn.1)
  exact_mod_cast hfx

#print axioms ambient_estimates
#print axioms ambient_tends

theorem envelope_bounds (C Cshift : ℝ) (hC : 0 < C) (hShift : 0 ≤ Cshift) (P : ℕ) (hP : 1 ≤ P) :
    ∀ᶠ n : ℕ in atTop,
      let Y := ambient C n
      let J := ell n^(2*P)
      (J:ℝ) ≤ xa n ∧
      (∀ (D : Finset ℕ) (h : ℕ), h ≤ J → (∀ d ∈ D, (d:ℝ) ≤ Cshift*la n) →
        (∀ d ∈ D ∪ translated D h, d < Y) ∧
        (∀ d ∈ translated (D ∪ translated D h) 1, (d:ℝ) ≤ (Real.log Y)^((4*P+1:ℕ):ℝ))) ∧
      (∀ (D : Finset ℕ) (k : ℕ), (k:ℝ) ≤ C*xa n → (∀ d ∈ D, (d:ℝ) ≤ Cshift*la n) →
        ∀ i < k, ∀ d ∈ D, (i+2+d:ℕ) ≤ 2*(Y:ℝ)) := by
  have hlog : ∀ᶠ n : ℕ in atTop, max 8 (4*Cshift) ≤ la n :=
    la_tends.eventually_ge_atTop _
  filter_upwards [ambient_estimates C hC,ell_compare,xa_eventually,
    X_dominates_ell (2*P) 1,X_dominates_ell 1 Cshift,hlog] with n hY hℓ hX hJ hd hlog
  dsimp only
  let Y := ambient C n
  let J := ell n^(2*P)
  let L := la n
  let Ylog := Real.log Y
  have hX0 := hX.2.1
  have hJ' : (J:ℝ) ≤ xa n := by unfold J; push_cast; simpa only [one_mul] using hJ
  have hL : 8 ≤ L := (le_max_left _ _).trans hlog
  have hLS : 4*Cshift ≤ L := (le_max_right _ _).trans hlog
  have hYlog : L/2 ≤ Ylog := hY.2.2.1
  have hYlog1 : 1 ≤ Ylog := by linarith
  have hell : (ell n:ℝ) ≤ Ylog^2 := by
    have h := pow_le_pow_left₀ (by linarith : 0≤L/2) hYlog 2
    nlinarith only [h,hℓ.2,hL,mul_nonneg (show 0≤L by linarith) (show 0≤L-8 by linarith)]
  have hL2 : Cshift*L ≤ Ylog^2 := by
    have h := pow_le_pow_left₀ (by linarith : 0≤L/2) hYlog 2
    nlinarith only [h,hLS,mul_nonneg (show 0≤L by linarith) (sub_nonneg.mpr hLS)]
  have hpJ : (J:ℝ) ≤ Ylog^(4*P) := by
    unfold J
    push_cast
    have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hell (2*P)
    rw [← pow_mul] at h
    simpa only [← Nat.mul_assoc] using h
  have hSx : Cshift*L ≤ xa n := by
    have hm' := mul_le_mul_of_nonneg_left hℓ.1 hShift
    rw [pow_one] at hd
    exact hm'.trans hd
  have hYlarge : 2*xa n < (Y:ℝ) := by
    have h := mul_lt_mul_of_pos_right (show (2:ℝ)<C+10 by linarith) hX0
    exact h.trans_le hY.1
  refine ⟨hJ',?_,?_⟩
  · intro D h hh hD
    have hhx : (h:ℝ) ≤ xa n := (by exact_mod_cast hh : (h:ℝ) ≤ J).trans hJ'
    have hhlog : (h:ℝ) ≤ Ylog^(4*P) := (by exact_mod_cast hh : (h:ℝ) ≤ J).trans hpJ
    have hunion x (hx : x ∈ D ∪ translated D h) : (x:ℝ) ≤ Cshift*L+h := by
      rcases Finset.mem_union.mp hx with hx|hx
      · exact (hD _ hx).trans (by linarith [Nat.cast_nonneg (α := ℝ) h])
      · obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
        push_cast
        exact add_le_add (hD d hd) (le_refl _)
    constructor
    · intro d hd
      have he : (d:ℝ)<(Y:ℝ) := (hunion d hd).trans_lt (by linarith only [hSx,hhx,hYlarge])
      exact_mod_cast he
    · intro d hd
      obtain ⟨d,hd0,rfl⟩ := Finset.mem_image.mp hd
      rw [Real.rpow_natCast,Nat.cast_add,Nat.cast_one]
      have h2p : Ylog^2 ≤ Ylog^(4*P) := pow_le_pow_right₀ hYlog1 (by omega)
      have h1p : 1 ≤ Ylog^(4*P) := one_le_pow₀ hYlog1
      calc
        _ ≤ (Cshift*L+(h:ℝ))+1 := by gcongr; exact hunion d hd0
        _ ≤ 3*Ylog^(4*P) := by linarith only [hL2.trans h2p,hhlog,h1p]
        _ ≤ _ := by rw [pow_succ,mul_comm]; gcongr; linarith only [hYlog,hL]
  · intro D k hk hD i hi d hd
    have hix : (i:ℝ) ≤ C*xa n := (by exact_mod_cast hi.le : (i:ℝ) ≤ k).trans hk
    have hdX := (hD d hd).trans hSx
    push_cast
    nlinarith only [hY.1,hix,hdX,hX.1,hX0,
      mul_nonneg hC.le hX0.le, (show (Y:ℝ) ≥ 3 by exact_mod_cast hY.2.2.2.2)]

#print axioms envelope_bounds

end
end OSP.Erdos912

namespace OSP.Erdos912
open Filter
open scoped BigOperators Topology
noncomputable section

def primeFudge (p : ℕ) : ℝ := if p.Prime then (1-(1:ℝ)/p)⁻¹ else 1
def primeFudgeProduct (B : ℕ) := ∏ p ∈ Finset.range B, primeFudge p

/-- Mertens' third theorem, only the coarse one-sided uniform consequence. -/
def MertensUpper : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ B : ℕ, 3 ≤ B → primeFudgeProduct B ≤ C*Real.log B

theorem primeFudge_ge_one (p : ℕ) : 1 ≤ primeFudge p := by
  by_cases hp : p.Prime
  · have hp1 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
    have hp0 : (0:ℝ)<p := zero_lt_one.trans hp1
    have hd : 0 < 1-(1:ℝ)/p := sub_pos.mpr ((div_lt_one hp0).mpr hp1)
    rw [primeFudge,if_pos hp,← one_div]
    apply (le_div_iff₀ hd).2
    linarith only [div_nonneg (show (0:ℝ)≤1 by norm_num) hp0.le]
  · simp [primeFudge,hp]

theorem primeLocal_le_fudge (D : Finset ℕ) (p : ℕ) : primeLocal p D ≤ primeFudge p ^ D.card := by
  by_cases hp : p.Prime
  · have hp1 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
    have hp0 : (0:ℝ)<p := zero_lt_one.trans hp1
    have hd : 0 < 1-(1:ℝ)/p := sub_pos.mpr ((div_lt_one hp0).mpr hp1)
    rw [primeLocal,primeFudge,if_pos hp,if_pos hp,inv_pow,← one_div]
    exact div_le_div_of_nonneg_right (sub_le_self 1 (div_nonneg (Nat.cast_nonneg _) hp0.le)) (pow_nonneg hd.le _)
  · simp [primeLocal,primeFudge,hp]

theorem primeLocal_le_one_of_large (D : Finset ℕ) (p : ℕ) (hD : ∀ d ∈ D, d < p) :
    primeLocal p D ≤ 1 := by
  by_cases hp : p.Prime
  · have he : residues p D = D.card := by
      unfold residues
      apply Finset.card_image_of_injOn
      intro d hd e he hde
      simpa only [Nat.mod_eq_of_lt (hD d hd),Nat.mod_eq_of_lt (hD e he)] using hde
    have hp1 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
    have hp0 : (0:ℝ)<p := zero_lt_one.trans hp1
    have hd : 0 < 1-(1:ℝ)/p := sub_pos.mpr ((div_lt_one hp0).mpr hp1)
    rw [primeLocal,if_pos hp,he,div_le_one (pow_pos hd _)]
    have hh : (-2:ℝ) ≤ -(1:ℝ)/p := by
      have := (div_lt_one hp0).mpr hp1
      rw [neg_div]
      linarith
    simpa [sub_eq_add_neg,neg_div,div_eq_mul_inv,mul_left_comm] using
      one_add_mul_le_pow hh D.card
  · simp [primeLocal,hp]

theorem singular_upper_finite (D : Finset ℕ) (B : ℕ) (hD : ∀ d ∈ D, d < B) :
    singularSeries D ≤ (primeFudgeProduct B)^D.card := by
  unfold singularSeries
  apply tprod_le_of_prod_le'
  · exact one_le_pow₀ (Finset.one_le_prod (fun p _ => primeFudge_ge_one p))
  intro s
  let f := fun p : ℕ => if p < B then primeFudge p^D.card else 1
  have hS (p : ℕ) : 0 ≤ primeLocal p D := by
    by_cases hp : p.Prime
    · have hp1 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
      have hp0 : (0:ℝ)<p := zero_lt_one.trans hp1
      have hc : (residues p D:ℝ) ≤ p := by exact_mod_cast residues_le p hp.pos D
      rw [primeLocal,if_pos hp]
      exact div_nonneg (sub_nonneg.mpr ((div_le_one hp0).mpr hc))
        (pow_nonneg (sub_nonneg.mpr ((div_le_one hp0).mpr hp1.le)) _)
    · simp [primeLocal,hp]
  calc
    _ ≤ ∏ p ∈ s, f p := Finset.prod_le_prod (fun p _ => hS p) (fun p _ => by
      unfold f
      split
      · exact primeLocal_le_fudge D p
      · rename_i hp
        exact primeLocal_le_one_of_large D p (fun d hd => (hD d hd).trans_le (le_of_not_gt hp)))
    _ ≤ ∏ p ∈ s ∪ Finset.range B, f p := by
      apply Finset.prod_le_prod_of_subset_of_one_le Finset.subset_union_left
      · intro p _
        unfold f
        split
        · exact pow_nonneg (zero_le_one.trans (primeFudge_ge_one p)) _
        · exact zero_le_one
      intro p _ _
      unfold f
      split
      · exact one_le_pow₀ (primeFudge_ge_one p)
      · exact le_rfl
    _ = _ := by
      have hEq : (∏ p ∈ s ∪ Finset.range B, f p) = ∏ p ∈ Finset.range B, f p := by
        symm
        apply Finset.prod_subset Finset.subset_union_right
        intro p _ hp
        unfold f
        simp [show ¬ p < B from fun h => hp (Finset.mem_range.mpr h)]
      rw [hEq,primeFudgeProduct,← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro p hp
      exact if_pos (Finset.mem_range.mp hp)

#print axioms singular_upper_finite
end
end OSP.Erdos912

namespace OSP.Erdos912

theorem normalized_vdc (X L Sopt R C0 CW CE CS CQ CN : ℝ) (r M P : ℕ)
    (hX : 0 < X) (hL : 1 ≤ L) (hS : 0 ≤ Sopt) (hR : 0≤R)
    (hC0 : 0≤C0) (hCW : 0≤CW) (hCE : 0≤CE) (hCS : 0≤CS) (hCQ : 0≤CQ) (hCN : 0≤CN)
    {H J E W S k Kpart Vpart : ℝ}
    (hH : L^P ≤ H) (hJ : J=H^2) (hE0 : 0≤E) (hW0 : 0≤W) (hS0 : 0≤S)
    (hK0 : 0≤Kpart) (hV0 : 0≤Vpart) (hk0 : 0≤k)
    (hkn : k ≤ C0*X) (hWin : W ≤ CW * L^r)
    (hSing : S ≤ CS*L^(2*r)) (hEv : E ≤ CE*X^(3/4:ℝ))
    (hK : Kpart ≤ CQ*X*L/H) (hV : Vpart ≤ CN*J)
    (hJX : J ≤ X) (hP : P = 2*r+2*M+3)
    (hSmall : L^(2*M+2*P)/X^(1/4:ℝ) ≤ R)
    (hJtop : J ≤ Sopt*L^(2*P))
     :
    ((k+J)/J)*(k*W^2+2*((H+(r:ℝ)^2)*(k*W^2)+J*(S*Kpart+E*(2+Vpart)))) ≤
      ((C0+1)*((C0*CW^2)*(3+2*(r:ℝ)^2)+2*(CS*CQ+CE*(2+CN*Sopt)*R)))*X^2/L^(2*M) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hLp : 1 ≤ L^P := one_le_pow₀ hL
  have hH1 : 1 ≤ H := hLp.trans hH
  have hH0 : 0 < H := zero_lt_one.trans_le hH1
  have hJ0 : 0 < J := by rw [hJ]; positivity
  have hC : 0 ≤ (C0+1)*X := by positivity
  have hKX : k+J ≤ (C0+1)*X := by linarith only [hkn,hJX]
  have hm2 : 0 < L^(2*M) := by positivity
  have hA2 : 0 ≤ (k*W^2+2*((H+(r:ℝ)^2)*(k*W^2)+J*(S*Kpart+E*(2+Vpart)))) := by positivity
  have hLH : L^(2*r+2*M+1) ≤ H := (pow_le_pow_right₀ hL (by omega)).trans hH
  have hsmall₁ : L^(2*r) / H ≤ 1/L^(2*M) := by
    apply (div_le_div_iff₀ hH0 hm2).2
    rw [one_mul,← pow_add]
    exact (pow_le_pow_right₀ hL (by omega)).trans hLH
  have hsmall₂ : (L^(2*r)*L)/H ≤ 1/L^(2*M) := by
    apply (div_le_div_iff₀ hH0 hm2).2
    rw [one_mul,← pow_succ,← pow_add]
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hLH
  have hdiag : k*W^2 ≤ (C0*CW^2)*X*L^(2*r) := by
    have hw := pow_le_pow_left₀ hW0 hWin 2
    rw [mul_pow,← pow_mul,Nat.mul_comm r 2] at hw
    have ht := mul_le_mul hkn hw (sq_nonneg W) (by positivity : 0≤C0*X)
    exact ht.trans_eq (by ring)
  have hcoeff : 1+2*(H+(r:ℝ)^2) ≤ (3+2*(r:ℝ)^2)*H := by
    nlinarith only [hH1,mul_nonneg (sq_nonneg (r:ℝ)) (sub_nonneg.mpr hH1)]
  have htermA : (1+2*(H+(r:ℝ)^2))*(k*W^2)/J ≤
        (C0*CW^2)*(3+2*(r:ℝ)^2)*X/L^(2*M) := by
    calc
      _ ≤ (3+2*(r:ℝ)^2)*H*((C0*CW^2)*X*L^(2*r))/J :=
        div_le_div_of_nonneg_right (mul_le_mul hcoeff hdiag (by positivity) (by positivity)) hJ0.le
      _ = (C0*CW^2)*(3+2*(r:ℝ)^2)*X*(L^(2*r)/H) := by rw [hJ]; field_simp
      _ ≤ _ := by
        simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hsmall₁ (by positivity : 0≤(C0*CW^2)*(3+2*(r:ℝ)^2)*X)
  have htermB : S*Kpart ≤ CS*CQ*X/L^(2*M) := by
    calc
      _ ≤ CS*L^(2*r)*(CQ*X*L/H) := mul_le_mul hSing hK hK0 (by positivity)
      _ = CS*CQ*X*((L^(2*r)*L)/H) := by ring
      _ ≤ _ := by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hsmall₂ (by positivity : 0≤CS*CQ*X)
  have hvar : 2+Vpart ≤ (2+CN*Sopt)*L^(2*P) := by
    have hVl := hV.trans (mul_le_mul_of_nonneg_left hJtop hCN)
    have hh := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2*P) hL) (by norm_num : (0:ℝ)≤2)
    linarith only [hVl,hh,show (2+CN*Sopt)*L^(2*P)=2*L^(2*P)+CN*(Sopt*L^(2*P)) by ring]
  have hXq : 0 < X^(1/4:ℝ) := Real.rpow_pos_of_pos hX _
  have hpow : X^(3/4:ℝ)*L^(2*P) ≤ R*X/L^(2*M) := by
    apply (le_div_iff₀ hm2).2
    have hh := mul_le_mul_of_nonneg_left ((div_le_iff₀ hXq).1 hSmall) (Real.rpow_nonneg hX.le (3/4:ℝ))
    rw [show X^(3/4:ℝ)*(R*X^(1/4:ℝ)) = R*(X^(3/4:ℝ)*X^(1/4:ℝ)) by ring,
      ← Real.rpow_add hX,show ((3/4:ℝ)+(1/4:ℝ))=1 by norm_num,Real.rpow_one] at hh
    rw [mul_assoc,← pow_add,Nat.add_comm (2*P)]
    exact hh
  have htermC : E*(2+Vpart) ≤ CE*(2+CN*Sopt)*R*X/L^(2*M) := by
    calc
      _ ≤ (CE*X^(3/4:ℝ))*((2+CN*Sopt)*L^(2*P)) := mul_le_mul hEv hvar (by positivity) (by positivity)
      _ = CE*(2+CN*Sopt)*(X^(3/4:ℝ)*L^(2*P)) := by ring
      _ ≤ _ := by
        simpa only [mul_div_assoc,mul_assoc] using mul_le_mul_of_nonneg_left hpow (by positivity : 0≤CE*(2+CN*Sopt))
  calc
    _ ≤ ((C0+1)*X/J)*(k*W^2+2*((H+(r:ℝ)^2)*(k*W^2)+J*(S*Kpart+E*(2+Vpart)))) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hKX hJ0.le) hA2
    _ = (C0+1)*X * ((1+2*(H+(r:ℝ)^2))*(k*W^2)/J + 2*(S*Kpart+E*(2+Vpart))) := by field_simp; ring
    _ ≤ (C0+1)*X*((C0*CW^2)*(3+2*(r:ℝ)^2)*X/L^(2*M)+
        2*(CS*CQ*X/L^(2*M)+CE*(2+CN*Sopt)*R*X/L^(2*M))) :=
      mul_le_mul_of_nonneg_left (add_le_add htermA (mul_le_mul_of_nonneg_left (add_le_add htermB htermC) (by norm_num))) hC
    _ = _ := by ring

#print axioms normalized_vdc
end OSP.Erdos912

namespace OSP.Erdos912
open Filter Set
open scoped BigOperators Topology
noncomputable section

theorem reciprocal_phase_cancellation
    (HL : CompactHL) (ME : MertensUpper) (VD : WeylVdCInput) (KL : FirstDerivativeSum)
    (r M j : ℕ) (hr : 0 < r) (hj : 0 < j)
    (c C q : ℝ) (hc : 0 < c) (hC : 0 < C) (hq : 0 ≤ q) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (D : Finset ℕ) (u v : ℕ), D.card = r → c*xa n ≤ (u:ℝ) → (v:ℝ) ≤ C*xa n →
      (∀ d ∈ D, (d:ℝ) ≤ q*la n) →
      ‖∑ i ∈ Finset.Ico u v, phase (((j:ℝ)*n)/(i+2:ℕ))*((tupleWeight D (i+2):ℝ):ℂ)‖ ≤
        B*xa n/(la n)^M := by
  let P := 2*r+2*M+3
  let J := fun n => ell n^(2*P)
  let H := fun n => ell n^P
  let L := la
  let X := xa
  let Y := ambient C
  let T := fun n : ℕ => (j:ℝ)*n
  let CW : ℝ := 2^r
  let Sopt : ℝ := 2^(2*P)
  have hP : 1 ≤ P := by unfold P; omega
  have hP0 : 0 < ((4*P+1:ℕ):ℝ) := by positivity
  obtain ⟨K,hK,hWin⟩ := weighted_window_cancellation_finite VD KL
  obtain ⟨CE0,hCE0,hHL⟩ := uniform_correlation_prefix_from_HL HL r hr (4*P+1:ℕ) (1/4) hP0 (by norm_num) (by norm_num)
  obtain ⟨CS0,hCS0,hmert⟩ := ME
  let CE := CE0*(C+11)^(3/4:ℝ)
  let CS := (2*CS0)^(2*r)
  let CQ := K*(C+2)^3/(2*(j:ℝ))
  let CN := 2*Real.pi*(2*(j:ℝ)*C/c^3)
  let coef := (C+1)*((C*CW^2)*(3+2*(r:ℝ)^2)+2*(CS*CQ+CE*(2+CN*Sopt)))
  have hKpos : 0 ≤ coef := by unfold coef CW CS CE CQ CN Sopt; positivity
  refine ⟨Real.sqrt coef,Real.sqrt_nonneg _,?_⟩
  have hHLC := (ambient_tends C hC).eventually hHL
  have hsml := (logpow_negligible ((2*M+2*P:ℕ):ℝ) (1/4) (by norm_num)).eventually_le_const (by norm_num : (0:ℝ)<1)
  filter_upwards [hHLC,ambient_estimates C hC,envelope_bounds C q hC hq P hP,
    xa_eventually,ell_compare, xa_tends.eventually_ge_atTop 1, hsml,
    X_dominates_ell (2*P) (4*(j:ℝ)/c^3),eventually_ge_atTop 1] with n hHLn hY hen hX hell hX1 hsml hJupper hn
  intro D u v hD hu hv hqD
  have hT : 0 < T n := by unfold T; exact mul_pos (by exact_mod_cast hj) (by exact_mod_cast (show 0<n by omega))
  have hX0 : 0<X n := hX.2.1
  have hL0 : 0<L n := zero_lt_one.trans_le hX.1
  have hJx : (J n:ℝ) ≤ X n := hen.1
  have hE0 : 0 ≤ CE := by unfold CE; positivity
  have hS0 : 0 ≤ CS := by unfold CS; positivity
  have hJH : (J n:ℝ) = (H n:ℝ)^2 := by unfold J H; push_cast; rw [← pow_mul,Nat.mul_comm P 2]
  have hHp : (L n)^P ≤ (H n:ℝ) := by unfold H; push_cast; exact pow_le_pow_left₀ hL0.le hell.1 _
  have hH0 : (0:ℝ)<H n := (pow_pos hL0 _).trans_le hHp
  have hJ0 : (0:ℝ)<J n := by rw [hJH]; positivity
  have hH0' : 0<H n := by exact_mod_cast hH0
  have hJ0' : 0<J n := by exact_mod_cast hJ0
  have hz : (T n)*L n = (j:ℝ)*(X n)^2 := by
    unfold T L X
    rw [hX.2.2.1]
    ring
  have hTform : T n = (j:ℝ)*(X n)^2/(L n) := (eq_div_iff hL0.ne').2 hz
  have hu' : c*X n ≤ ((u+2:ℕ):ℝ) := hu.trans (by push_cast; linarith)
  have hden :
      2*T n*(J n:ℝ)/((u+2:ℕ):ℝ)^3 ≤ (2*(j:ℝ)/c^3)*(J n:ℝ)/(X n*L n) := by
    calc
      _ ≤ 2*T n*(J n:ℝ)/(c*X n)^3 := div_le_div_of_nonneg_left (by positivity)
        (by positivity) (pow_le_pow_left₀ (by positivity) hu' _)
      _ = _ := by rw [hTform]; field_simp
  have hup : 2*T n*(J n:ℝ)/((u+2:ℕ):ℝ)^3 ≤ 1/2 := by
    apply hden.trans
    apply (div_le_iff₀ (mul_pos hX0 hL0)).2
    have hJupper' : (4*(j:ℝ)/c^3)*(J n:ℝ) ≤ X n := by simpa only [J,Nat.cast_pow] using hJupper
    have hh : X n ≤ X n*L n := le_mul_of_one_le_right hX0.le hX.1
    linarith only [hJupper',hh,
      show (4*(j:ℝ)/c^3)*(J n:ℝ)=2*((2*(j:ℝ)/c^3)*(J n:ℝ)) by ring]
  have hY0 : (0:ℝ)<Y n := by
    have h0 := hY.1
    change (C+10)*X n ≤ (Y n:ℝ) at h0
    exact (by positivity : 0 < (C+10)*X n).trans_le h0
  have hYlog : Real.log (Y n) ≤ 2*L n := by
    apply (Real.log_le_log hY0 (by linarith)).trans hY.2.2.2.1
  let W := CW*L n ^ r
  let S := CS*L n ^ (2*r)
  let E := CE*X n^(3/4:ℝ)
  have hW : ∀ i ∈ Finset.Ico u v, tupleWeight D (i+2) ≤ W := by
    intro i hi
    unfold tupleWeight W CW
    rw [← mul_pow,← hD]
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    intro d hd
    have ha := hen.2.2 D v hv hqD i (Finset.mem_Ico.mp hi).2 d hd
    have hlog := Real.log_le_log (by exact_mod_cast (show 0 < i+2+d by omega)) ha
    exact ArithmeticFunction.vonMangoldt_le_log.trans (hlog.trans hY.2.2.2.1)
  have hS : ∀ h ∈ Finset.Ico 1 (J n), h ∉ collisionOffsets D →
      singularSeries (D ∪ translated D h) ≤ S := by
    intro h hh hh'
    have hs := (hen.2.1 D h (Finset.mem_Ico.mp hh).2.le hqD).1
    have hcc : (D ∪ translated D h).card = 2*r := by
      rw [Finset.card_union_of_disjoint (if_noncollision_disjoint D hh'),translated_card,hD,two_mul]
    calc
      _ ≤ (primeFudgeProduct (Y n))^(2*r) := by simpa only [hcc] using singular_upper_finite _ _ hs
      _ ≤ (2*CS0*L n)^(2*r) := by
        apply pow_le_pow_left₀ (zero_le_one.trans (Finset.one_le_prod (fun p _ => primeFudge_ge_one p))) _ _
        exact (hmert (Y n) hY.2.2.2.2).trans (by nlinarith only [mul_le_mul_of_nonneg_left hYlog (zero_le_one.trans hCS0)])
      _ = _ := by unfold S CS; rw [mul_pow]
  have hPrefix : ∀ h ∈ Finset.Ico 1 (J n), h ∉ collisionOffsets D → ∀ k ≤ v,
      |∑ i ∈ Finset.Icc 1 k, tupleWeight (translated (D ∪ translated D h) 1) i -
          singularSeries (translated (D ∪ translated D h) 1)*k| ≤ E := by
    intro h hh hh' k hk
    have ht := (hen.2.1 D h (Finset.mem_Ico.mp hh).2.le hqD).2
    have hvY : v ≤ Y n := by
      have hh : (v:ℝ) ≤ (Y n:ℝ) := hv.trans (by linarith only [hY.1,hX0])
      exact_mod_cast hh
    apply (hHLn D hD h hh' ht k (hk.trans hvY)).trans
    unfold E CE
    rw [show ((1/2:ℝ)+1/4)=3/4 by norm_num, mul_assoc, ← Real.mul_rpow (by positivity : 0≤ C+11) hX0.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hY0.le hY.2.1 (by norm_num)) hCE0
  have main := hWin D u v (J n) (H n) (T n) W S E hJ0' hH0' hT (by unfold W; positivity)
    (by unfold S; positivity) (by unfold E; positivity) hup hW hS hPrefix
  let Kpart := K*((v+2:ℕ):ℝ)^3/(2*T n*(H n:ℝ))
  let Vpart := 2*Real.pi*(2*T n*(J n:ℝ)/((u+2:ℕ):ℝ)^3)*(v:ℝ)
  have hKP : Kpart ≤ CQ*X n*L n/(H n:ℝ) := by
    have hv2 : ((v+2:ℕ):ℝ) ≤ (C+2)*X n := by push_cast; linarith only [hv,hX1]
    calc
      _ ≤ K*((C+2)*X n)^3/(2*T n*(H n:ℝ)) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        gcongr
      _ = _ := by unfold CQ; rw [hTform]; field_simp
  have hVP : Vpart ≤ CN*(J n:ℝ) := by
    calc
      _ ≤ 2*Real.pi*((2*(j:ℝ)/c^3)*(J n:ℝ)/(X n*L n))*(C*X n) := by
        unfold Vpart
        gcongr
      _ = CN*(J n:ℝ)/L n := by unfold CN; field_simp
      _ ≤ _ := div_le_self (by unfold CN; positivity) hX.1
  have hJT : (J n:ℝ) ≤ Sopt*L n^(2*P) := by
    unfold J Sopt L
    push_cast
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hell.2 _
  have hsc : L n ^ (2*M+2*P)/X n^(1/4:ℝ) ≤ 1 := by
    rwa [Real.rpow_natCast] at hsml
  have hfinal := normalized_vdc (X n) (L n) Sopt 1 C CW CE CS CQ CN r M P hX0 hX.1
    (by unfold Sopt; positivity) (by norm_num) hC.le (by unfold CW; positivity) hE0 hS0
    (by unfold CQ; positivity) (by unfold CN; positivity)
    hHp hJH (by positivity) (by positivity) (by positivity)
    (by unfold Kpart; positivity) (by unfold Vpart; positivity) (Nat.cast_nonneg _) hv le_rfl le_rfl le_rfl hKP hVP
    hJx rfl hsc hJT
  have hfinal' : ‖∑ i ∈ Finset.Ico u v, phase (T n/(i+2:ℕ))*(tupleWeight D (i+2):ℂ)‖^2 ≤
        (Real.sqrt coef*X n/L n^M)^2 := by
    rw [hD] at main
    apply main.trans (hfinal.trans_eq _)
    rw [div_pow,mul_pow,Real.sq_sqrt hKpos,show (L n ^ M)^2 = L n^(2*M) by rw [← pow_mul,Nat.mul_comm M 2]]
    simp only [coef,mul_one]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hfinal'

#print axioms reciprocal_phase_cancellation
end
end OSP.Erdos912

namespace OSP.Erdos912
open Filter Set
open scoped BigOperators Topology
noncomputable section

/-- Weighted Erdős–Turán discrepancy inequality for half-open circle intervals.
    Equivalently apply the usual unweighted inequality to rational weights
    by repetition and pass to nonnegative real weights by continuity. -/
def WeightedErdosTuran : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : Finset ℕ) (w y : ℕ → ℝ) (a b : ℝ) (J : ℕ),
    (∀ i ∈ s, 0 ≤ w i) → 0 ≤ a → a ≤ b → b ≤ 1 → 0 < J →
    |(∑ i ∈ s.filter (fun i => Int.fract (y i) ∈ Ico a b), w i)-(b-a)*(∑ i ∈ s, w i)| ≤
      K*((∑ i ∈ s,w i)/(J+1:ℕ)+
        ∑ j ∈ Finset.Icc 1 J, ‖∑ i ∈ s, phase ((j:ℝ)*y i)*(w i:ℂ)‖/(j:ℝ))

theorem discrepancy_half_open
    (HL : CompactHL) (ME : MertensUpper) (VD : WeylVdCInput) (KL : FirstDerivativeSum)
    (ET : WeightedErdosTuran) (r M : ℕ) (hr : 0 < r)
    (c C q η : ℝ) (hc : 0 < c) (hC : 0 < C) (hq : 0 ≤ q) (hη : 0 < η) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (D : Finset ℕ) (u v : ℕ), D.card = r → c*xa n ≤ (u:ℝ) → (v:ℝ) ≤ C*xa n →
      (∀ d ∈ D, (d:ℝ) ≤ q*la n) →
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      |(∑ i ∈ (Finset.Ico u v).filter (fun i => Int.fract ((n:ℝ)/(i+2:ℕ)) ∈ Ico a b),
          tupleWeight D (i+2)) - (b-a)*(∑ i ∈ Finset.Ico u v, tupleWeight D (i+2))| ≤
        η*(∑ i ∈ Finset.Ico u v, tupleWeight D (i+2)) + B*xa n/(la n)^M := by
  obtain ⟨K,hK,hET⟩ := ET
  obtain ⟨J,hJ⟩ := exists_nat_ge (max 1 (K/η))
  have hJ0 : 0 < J := by
    by_contra! h
    have hj : J = 0 := by omega
    rw [hj] at hJ
    have hbad := (le_max_left (1:ℝ) (K/η)).trans hJ
    norm_num at hbad
  have hJK : K/(J+1:ℕ) ≤ η := by
    apply (div_le_iff₀ (by positivity)).2
    have hk := (div_le_iff₀ hη).1 ((le_max_right _ _).trans hJ)
    push_cast
    nlinarith only [hk,hη]
  classical
  have each (j : Fin (J+1)) : ∃ Bj : ℝ, 0 ≤ Bj ∧
      ∀ᶠ n : ℕ in atTop,
        ∀ (D : Finset ℕ) (u v : ℕ), D.card = r → c*xa n ≤ (u:ℝ) → (v:ℝ) ≤ C*xa n →
          (∀ d ∈ D, (d:ℝ) ≤ q*la n) → 0 < (j:ℕ) →
          ‖∑ i ∈ Finset.Ico u v, phase (((j:ℝ)*n)/(i+2:ℕ))*((tupleWeight D (i+2):ℝ):ℂ)‖ ≤
            Bj*xa n/(la n)^M := by
    by_cases hj : 0 < (j:ℕ)
    · obtain ⟨Bj,hBj,hh⟩ := reciprocal_phase_cancellation HL ME VD KL r M j hr hj c C q hc hC hq
      exact ⟨Bj,hBj,hh.mono (fun n hn D u v hD hu hv hq _ => hn D u v hD hu hv hq)⟩
    · exact ⟨0,by norm_num,Eventually.of_forall (fun _ _ _ _ _ _ _ _ hm => (hj hm).elim)⟩
  choose Q hQ hBounds using each
  let qs := fun j : ℕ => if h : j < J+1 then Q ⟨j,h⟩/(j:ℝ) else 0
  let B := K*(∑ j ∈ Finset.Icc 1 J, qs j)
  have hQs (j : ℕ) : 0 ≤ qs j := by unfold qs; split; exact div_nonneg (hQ _) (Nat.cast_nonneg _); exact le_refl _
  refine ⟨B,mul_nonneg hK (Finset.sum_nonneg fun j _ => hQs j),?_⟩
  have hh : ∀ᶠ n : ℕ in atTop, ∀ j : Fin (J+1), ∀ (D : Finset ℕ) (u v : ℕ),
      D.card = r → c*xa n ≤ (u:ℝ) → (v:ℝ) ≤ C*xa n →
      (∀ d ∈ D, (d:ℝ) ≤ q*la n) → 0 < (j:ℕ) →
      ‖∑ i ∈ Finset.Ico u v, phase (((j:ℝ)*n)/(i+2:ℕ))*((tupleWeight D (i+2):ℝ):ℂ)‖ ≤
        Q j*xa n/(la n)^M := by exact (Filter.eventually_all).2 hBounds
  filter_upwards [hh,xa_eventually] with n hnon hX
  intro D u v hD hu hv hqD a b ha hab hb
  let mass := ∑ i ∈ Finset.Ico u v, tupleWeight D (i+2)
  let w := fun i => tupleWeight D (i+2)
  have hMass : 0 ≤ mass := Finset.sum_nonneg fun i _ => Finset.prod_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hE := hET (Finset.Ico u v) w (fun i => (n:ℝ)/(i+2:ℕ)) a b J
    (fun _ _ => Finset.prod_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)) ha hab hb hJ0
  apply hE.trans
  have h₀ : K*(mass/(J+1:ℕ)) ≤ η*mass := by
    rw [show K*(mass/(J+1:ℕ)) = K/(J+1:ℕ)*mass by ring]
    exact mul_le_mul_of_nonneg_right hJK hMass
  have hsum : (∑ j ∈ Finset.Icc 1 J, ‖∑ i ∈ Finset.Ico u v, phase ((j:ℝ)*((n:ℝ)/(i+2:ℕ)))*(w i:ℂ)‖/(j:ℝ)) ≤
      (∑ j ∈ Finset.Icc 1 J, qs j)*(xa n/(la n)^M) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    have hj0 : 0 < j := (Finset.mem_Icc.mp hj).1
    have hjJ := Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2
    let j' : Fin (J+1) := ⟨j,hjJ⟩
    have h := hnon j' D u v hD hu hv hqD hj0
    have he : (∑ i ∈ Finset.Ico u v, phase ((j:ℝ)*((n:ℝ)/(i+2:ℕ)))*(w i:ℂ)) =
      ∑ i ∈ Finset.Ico u v, phase (((j':ℝ)*n)/(i+2:ℕ))*(w i:ℂ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_div_assoc]
    rw [he,show qs j = Q j'/(j:ℝ) by unfold qs; rw [dif_pos hjJ]]
    exact (div_le_div_of_nonneg_right h (Nat.cast_nonneg _)).trans_eq (by ring)
  rw [mul_add]
  exact add_le_add h₀ ((mul_le_mul_of_nonneg_left hsum hK).trans_eq (by unfold B; ring))

#print axioms discrepancy_half_open

theorem untwisted_windows_from_HL (HL : CompactHL) (r : ℕ) (hr : 0 < r)
    (C q : ℝ) (hC : 0 < C) (hq : 0 ≤ q) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (D : Finset ℕ) (u v : ℕ), D.card = r → u ≤ v → (v:ℝ) ≤ C*xa n →
      (∀ d ∈ D, (d:ℝ) ≤ q*la n) →
      |(∑ i ∈ Finset.Ico u v, tupleWeight D (i+2))-singularSeries D*((v:ℝ)-u)| ≤ E*xa n^(3/4:ℝ) := by
  obtain ⟨E,hE,hH⟩ := HL r hr 5 (1/4) (by norm_num) (by norm_num) (by norm_num)
  let B := E*(C+11)^(3/4:ℝ)
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨2*B,by positivity,?_⟩
  have hHA := (ambient_tends C hC).eventually hH
  filter_upwards [hHA,ambient_estimates C hC,envelope_bounds C q hC hq 1 (by norm_num),xa_eventually] with n hHn hY hen hX
  intro D u v hD huv hv hqD
  have hh : D ∪ translated D 0 = D := by simp [translated]
  have ht := (hen.2.1 D 0 (Nat.zero_le _) hqD).2
  rw [hh] at ht
  have hvY : v ≤ ambient C n := by
    have h := hv.trans (show C*xa n ≤ (ambient C n:ℝ) by linarith only [hY.1,hX.2.1])
    exact_mod_cast h
  have hprefix (i : ℕ) (hi : i ≤ v) :
      |∑ k ∈ Finset.Icc 1 i, tupleWeight (translated D 1) k - singularSeries (translated D 1)*i| ≤
        B*xa n^(3/4:ℝ) := by
    have h := hHn i (hi.trans hvY) (translated D 1) (by rw [translated_card,hD])
      (fun d hd => ⟨by obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hd; omega,
        by simpa using ht d hd⟩)
    apply h.trans
    unfold B
    rw [show ((1/2:ℝ)+1/4)=3/4 by norm_num,mul_assoc, ← Real.mul_rpow (by positivity : 0≤C+11) hX.2.1.le]
    have hY0 : (0:ℝ) ≤ ambient C n := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hY0 hY.2.1 (by norm_num)) hE
  exact (untwisted_window_prefix D u v huv hprefix).trans_eq (by ring)

#print axioms untwisted_windows_from_HL


theorem boundary_phase_rectangles
    (HL : CompactHL) (ME : MertensUpper) (VD : WeylVdCInput) (KL : FirstDerivativeSum)
    (ET : WeightedErdosTuran) (r M : ℕ) (hr : 0 < r)
    (c C q η : ℝ) (hc : 0 < c) (hC : 0 < C) (hq : 0 ≤ q) (hη : 0 < η) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (D : Finset ℕ) (u v : ℕ), D.card = r → u ≤ v → c*xa n ≤ (u:ℝ) → (v:ℝ) ≤ C*xa n →
      (∀ d ∈ D, (d:ℝ) ≤ q*la n) →
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      |(∑ i ∈ (Finset.Ico u v).filter (fun i => Int.fract ((n:ℝ)/(i+2:ℕ)) ∈ Ico a b),
          tupleWeight D (i+2)) - (b-a)*singularSeries D*((v:ℝ)-u)| ≤
        η*xa n*singularSeries D + B*xa n/(la n)^M := by
  let δ := η/C
  have hδ : 0 < δ := div_pos hη hC
  obtain ⟨B,hB,hET⟩ := discrepancy_half_open HL ME VD KL ET r M hr c C q δ hc hC hq hδ
  obtain ⟨E,hE,hHL⟩ := untwisted_windows_from_HL HL r hr C q hC hq
  refine ⟨B+(δ+1)*E,by positivity,?_⟩
  have hsmall := (logpow_negligible (M:ℝ) (1/4) (by norm_num)).eventually_le_const (by norm_num : (0:ℝ)<1)
  filter_upwards [hET,hHL,hsmall,xa_eventually] with n hETn hHLn hsm hx
  intro D u v hD huv hu hv hqD a b ha hab hb
  let mass := ∑ i ∈ Finset.Ico u v, tupleWeight D (i+2)
  let target := singularSeries D*((v:ℝ)-u)
  let hit := ∑ i ∈ (Finset.Ico u v).filter (fun i => Int.fract ((n:ℝ)/(i+2:ℕ)) ∈ Ico a b),
    tupleWeight D (i+2)
  have h1 : |hit-(b-a)*mass| ≤ δ*mass+B*xa n/(la n)^M := hETn D u v hD hu hv hqD a b ha hab hb
  have h2 : |mass-target| ≤ E*xa n^(3/4:ℝ) := hHLn D u v hD huv hv hqD
  have hSX : 0 ≤ singularSeries D := singular_nonnegative _
  have hT : target ≤ singularSeries D*(C*xa n) := mul_le_mul_of_nonneg_left
    (by linarith only [hv,Nat.cast_nonneg (α := ℝ) u]) hSX
  have hmass : mass ≤ singularSeries D*(C*xa n)+E*xa n^(3/4:ℝ) := by linarith only [(abs_le.mp h2).2,hT]
  have hh : (xa n)^(3/4:ℝ) ≤ xa n/(la n)^M := by
    rw [Real.rpow_natCast] at hsm
    apply (le_div_iff₀ (pow_pos (zero_lt_one.trans_le hx.1) _)).2
    have hp := (div_le_iff₀ (Real.rpow_pos_of_pos hx.2.1 _)).1 hsm
    rw [one_mul] at hp
    have h := mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hx.2.1.le (3/4:ℝ))
    rw [← Real.rpow_add hx.2.1,show ((3/4:ℝ)+(1/4:ℝ))=1 by norm_num,Real.rpow_one] at h
    exact h
  change |hit-(b-a)*singularSeries D*((v:ℝ)-u)| ≤ _
  rw [mul_assoc]
  calc
    _ ≤ |hit-(b-a)*mass| + |(b-a)*mass-(b-a)*target| := abs_sub_le _ _ _
    _ ≤ (δ*mass+B*xa n/(la n)^M)+E*xa n^(3/4:ℝ) := by
      refine add_le_add h1 ?_
      rw [← mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr hab)]
      exact (mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hab)).trans
        (mul_le_of_le_one_left (mul_nonneg hE (Real.rpow_nonneg hx.2.1.le _)) (by linarith only [ha,hb]))
    _ ≤ (δ*(singularSeries D*(C*xa n)+E*xa n^(3/4:ℝ))+B*xa n/(la n)^M)+E*xa n^(3/4:ℝ) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hmass hδ.le) le_rfl) le_rfl
    _ = η*xa n*singularSeries D+B*xa n/(la n)^M+((δ+1)*E)*xa n^(3/4:ℝ) := by
      have hδc : δ*C = η := div_mul_cancel₀ _ hC.ne'
      calc
        _ = (δ*C)*xa n*singularSeries D+B*xa n/(la n)^M+((δ+1)*E)*xa n^(3/4:ℝ) := by ring
        _ = _ := by rw [hδc]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hh (by positivity : 0≤(δ+1)*E)
      calc
        _ ≤ η*xa n*singularSeries D+B*xa n/(la n)^M+((δ+1)*E)*(xa n/(la n)^M) :=
          add_le_add (le_refl _) h
        _ = _ := by ring

#print axioms boundary_phase_rectangles

end
end OSP.Erdos912

namespace OSP.Erdos912
open scoped BigOperators

theorem nat_floor_div_real (n m : ℕ) : ⌊(n:ℝ)/m⌋₊ = n/m := by
  rw [Nat.floor_div_natCast,Nat.floor_natCast]

theorem same_floor_iff_frac {a b : ℝ} (ha : b ≤ a) :
    ⌊a⌋ = ⌊b⌋ ↔ a-b ≤ Int.fract a := by
  have h₁ := Int.floor_le a
  have h₂ := Int.lt_floor_add_one a
  have he : Int.fract a = a - (⌊a⌋:ℤ) := rfl
  rw [eq_comm,Int.floor_eq_iff,he]
  constructor
  · intro hab
    linarith [hab.1]
  · intro hab
    exact ⟨by linarith,ha.trans_lt h₂⟩

theorem reciprocal_same_bin (n m d : ℕ) (hm : 0 < m) :
    n/m = n/(m+d) ↔ (n:ℝ)/m-(n:ℝ)/(m+d:ℕ) ≤ Int.fract ((n:ℝ)/m) := by
  have hmono : (n:ℝ)/(m+d:ℕ) ≤ (n:ℝ)/m :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hm) (by exact_mod_cast (Nat.le_add_right m d))
  have h := same_floor_iff_frac hmono
  have hnc : (0:ℝ) ≤ (n:ℝ)/m := by positivity
  have hnc' : (0:ℝ) ≤ (n:ℝ)/(m+d:ℕ) := by positivity
  rw [← Int.natCast_floor_eq_floor hnc,← Int.natCast_floor_eq_floor hnc',nat_floor_div_real,nat_floor_div_real] at h
  simpa only [Int.ofNat_inj] using h

theorem reciprocal_threshold_exact (n m d : ℕ) (hm : 0 < m) :
    (n:ℝ)/m-(n:ℝ)/(m+d:ℕ) = (n:ℝ)*d/((m:ℝ)*((m+d:ℕ):ℝ)) := by
  have hm₁ : (0:ℝ)<m := by exact_mod_cast hm
  have hm₂ : (0:ℝ)<(m+d:ℕ) := by exact_mod_cast (show 0<m+d by omega)
  field_simp
  push_cast
  ring

#print axioms reciprocal_same_bin

theorem reciprocal_threshold_approx {n m d : ℕ} {X L c q : ℝ}
    (hX : 0 < X) (hL : 0 < L) (hc : 0 < c) (hq : 0 ≤ q)
    (hx : X^2=(n:ℝ)*L) (hm : c*X ≤ (m:ℝ)) (hd : (d:ℝ) ≤ q*L) :
    |((n:ℝ)/m-(n:ℝ)/(m+d:ℕ))-(d:ℝ)/(L*((m:ℝ)/X)^2)| ≤ q^2*L/(c^3*X) := by
  have hm0 : (0:ℝ)<m := (mul_pos hc hX).trans_le hm
  have hm0' : 0 < m := by exact_mod_cast hm0
  have hmd : (m:ℝ) ≤ (m+d:ℕ) := by exact_mod_cast Nat.le_add_right m d
  have hmd0 := hm0.trans_le hmd
  have hn : (n:ℝ) = X^2/L := (eq_div_iff hL.ne').2 hx.symm
  have ht : (d:ℝ)/(L*((m:ℝ)/X)^2) = (n:ℝ)*d/(m:ℝ)^2 := by rw [hn]; field_simp
  have he : (n:ℝ)*d/((m:ℝ)*((m+d:ℕ):ℝ))-(n:ℝ)*d/(m:ℝ)^2 =
      -((n:ℝ)*(d:ℝ)^2/((m:ℝ)^2*((m+d:ℕ):ℝ))) := by push_cast; field_simp; ring
  rw [reciprocal_threshold_exact n m d hm0',ht,he,abs_neg,abs_of_nonneg (by positivity)]
  calc
    _ ≤ (n:ℝ)*(q*L)^2/((c*X)^2*(c*X)) := by
      apply div_le_div₀ (by positivity)
      · gcongr
      · positivity
      · exact mul_le_mul (pow_le_pow_left₀ (by positivity) hm _) (hm.trans hmd) (by positivity) (by positivity)
    _ = _ := by rw [hn]; field_simp

theorem clip_complement_lipschitz (a b : ℝ) :
    |max 0 (1-a)-max 0 (1-b)| ≤ |a-b| := by
  by_cases hab : a ≤ b
  · have hm : max 0 (1-b) ≤ max 0 (1-a) := max_le_max (le_refl _) (by linarith)
    rw [abs_of_nonneg (sub_nonneg.mpr hm),abs_of_nonpos (sub_nonpos.mpr hab)]
    rcases le_or_gt 0 (1-b) with h|h
    · rw [max_eq_right h,max_eq_right (by linarith)]
      ring_nf
      exact le_refl _
    · rw [max_eq_left h.le]
      by_cases ha : 0 ≤ 1-a
      · rw [max_eq_right ha]; linarith
      · rw [max_eq_left (le_of_not_ge ha)]; linarith
  · have hb := le_of_not_ge hab
    have hm : max 0 (1-a) ≤ max 0 (1-b) := max_le_max (le_refl _) (by linarith)
    rw [abs_of_nonpos (sub_nonpos.mpr hm),abs_of_nonneg (sub_nonneg.mpr hb)]
    rcases le_or_gt 0 (1-a) with h|h
    · rw [max_eq_right h,max_eq_right (by linarith)]
      linarith
    · rw [max_eq_left h.le]
      by_cases hb' : 0 ≤ 1-b
      · rw [max_eq_right hb']; linarith
      · rw [max_eq_left (le_of_not_ge hb')]; linarith

#print axioms reciprocal_threshold_approx
#print axioms clip_complement_lipschitz


def clip01 (t : ℝ) : ℝ := min 1 (max 0 t)
noncomputable def profileFn (d : ℕ) (L s : ℝ) : ℝ := max 0 (1-(d:ℝ)/(L*s^2))

theorem clip01_bounds (t : ℝ) : 0 ≤ clip01 t ∧ clip01 t ≤ 1 :=
    ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem clip01_mono : Monotone clip01 := fun _ _ h => min_le_min le_rfl (max_le_max le_rfl h)

theorem one_sub_clip (t : ℝ) (ht : 0 ≤ t) : 1-clip01 t = max 0 (1-t) := by
  unfold clip01
  rw [max_eq_right ht]
  by_cases h : t ≤ 1
  · rw [min_eq_right h,max_eq_right (sub_nonneg.mpr h)]
  · have h' := le_of_lt (lt_of_not_ge h)
    rw [min_eq_left h',max_eq_left (sub_nonpos.mpr h'),sub_self]

theorem clip01_lipschitz (s t : ℝ) : |clip01 s-clip01 t| ≤ |s-t| := by
  have hs := one_sub_clip (max 0 s) (le_max_left _ _)
  have ht := one_sub_clip (max 0 t) (le_max_left _ _)
  simp only [clip01,max_eq_right (le_max_left (0:ℝ) s)] at hs
  simp only [clip01,max_eq_right (le_max_left (0:ℝ) t)] at ht
  have hm := clip_complement_lipschitz (max 0 t) (max 0 s)
  rw [← hs,← ht] at hm
  have heq : (1-min 1 (max 0 t))-(1-min 1 (max 0 s)) = clip01 s-clip01 t := by unfold clip01; ring
  rw [heq] at hm
  apply hm.trans
  have h := clip_complement_lipschitz (1-t) (1-s)
  rw [sub_sub_cancel,sub_sub_cancel,show (1-t)-(1-s)=s-t by ring] at h
  exact h

theorem fractional_clip_iff {x t : ℝ} (hx : x ∈ Set.Ico (0:ℝ) 1) :
    x ∈ Set.Ico (clip01 t) 1 ↔ t ≤ x := by
  constructor
  · intro h
    have h0 : max 0 t < 1 := by
      by_contra! hh
      have h' : clip01 t = 1 := min_eq_left hh
      rw [h'] at h
      exact (not_le_of_gt h.2) h.1
    exact (le_max_right 0 t).trans (by simpa only [clip01,min_eq_right h0.le] using h.1)
  · intro h
    exact ⟨(min_le_right _ _).trans (max_le hx.1 h),hx.2⟩

theorem ratio_decreases {n d x y : ℝ} (hn : 0 ≤ n) (hd : 0 ≤ d) (hx : 0 < x) (hxy : x ≤ y) :
    n*d/(y*(y+d)) ≤ n*d/(x*(x+d)) := by
  apply div_le_div_of_nonneg_left (mul_nonneg hn hd) (by positivity)
  exact mul_le_mul hxy (by linarith) (by positivity) (by linarith)

theorem bulk_cutoff_bounds {n m d : ℕ} {X L a b q : ℝ}
    (hX : 0 < X) (hL : 0 < L) (ha : 0 < a) (hq : 0 ≤ q) (hXL : X^2=(n:ℝ)*L)
    (hm : (m:ℝ)/X ∈ Set.Icc a b) (hd : (d:ℝ) ≤ q*L) :
    let τ := (n:ℝ)/m-(n:ℝ)/(m+d:ℕ)
    (d:ℝ)/(L*b^2)-q^2*L/(a^3*X) ≤ τ ∧ τ ≤ (d:ℝ)/(L*a^2)+q^2*L/(a^3*X) := by
  dsimp only
  have hm0 : a*X ≤ (m:ℝ) := by have h := (le_div_iff₀ hX).1 hm.1; linarith
  have hcut := abs_le.mp (reciprocal_threshold_approx hX hL ha hq hXL hm0 hd)
  have hb := ha.trans_le (hm.1.trans hm.2)
  have hmx := ha.trans_le hm.1
  have hdown : (d:ℝ)/(L*b^2) ≤ (d:ℝ)/(L*((m:ℝ)/X)^2) := by
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmx.le hm.2 _) hL.le
  have hup : (d:ℝ)/(L*((m:ℝ)/X)^2) ≤ (d:ℝ)/(L*a^2) := by
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hm.1 _) hL.le
  exact ⟨by linarith only [hdown,hcut.1],by linarith only [hup,hcut.2]⟩

#print axioms bulk_cutoff_bounds

end OSP.Erdos912

namespace OSP.Erdos912
open Finset
open scoped BigOperators
noncomputable section

def anchor (D : Finset ℕ) (a : ℕ) : Finset ℕ := D.image (·-a)

theorem anchor_translate_inverse (D : Finset ℕ) (a : ℕ) (h : ∀ d ∈ D, a ≤ d) :
    translated (anchor D a) a = D := by
  ext d
  unfold translated anchor
  rw [Finset.image_image]
  constructor
  · intro hd
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hd
    simpa only [Function.comp_apply,Nat.sub_add_cancel (h x hx)] using hx
  · intro hd
    exact Finset.mem_image.mpr ⟨d,hd,Nat.sub_add_cancel (h d hd)⟩

theorem translate_anchor_inverse (D : Finset ℕ) (a : ℕ) :
    anchor (translated D a) a = D := by
  unfold anchor translated
  rw [Finset.image_image]
  simp [Function.comp_def]

theorem anchor_card (D : Finset ℕ) (a : ℕ) (h : ∀ d ∈ D, a ≤ d) :
    (anchor D a).card = D.card := by
  rw [← translated_card _ a,anchor_translate_inverse D a h]

theorem min_of_translated (D : Finset ℕ) (a : ℕ) (h0 : 0 ∈ D) :
    (translated D a).min' (by
      exact ⟨a,Finset.mem_image.mpr ⟨0,h0,zero_add _⟩⟩) = a := by
  apply le_antisymm
  · have ha : a ∈ translated D a := Finset.mem_image.mpr ⟨0,h0,zero_add _⟩
    exact Finset.min'_le _ _ ha
  · apply Finset.le_min'
    intro d hd
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hd
    omega

def anchoredPool (N r : ℕ) : Finset (Finset ℕ) :=
  ((Finset.range N).powersetCard r).filter (fun D => 0 ∈ D)

def pairedPool (N r : ℕ) : Finset (Finset ℕ × ℕ) :=
  ((anchoredPool N r) ×ˢ Finset.Icc 1 N).filter (fun p => ∀ d ∈ p.1, d+p.2 ≤ N)

theorem trans_pair_mem (N r : ℕ) (p : Finset ℕ × ℕ) (hp : p ∈ pairedPool N r) :
    translated p.1 p.2 ∈ (Finset.Icc 1 N).powersetCard r := by
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hp
  obtain ⟨h₁,h₃⟩ := Finset.mem_product.mp h₁
  obtain ⟨h₁,h0⟩ := Finset.mem_filter.mp h₁
  obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp h₁
  apply Finset.mem_powersetCard.mpr
  refine ⟨?_,(translated_card _ _).trans hcard⟩
  intro x hx
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_Icc.mpr ⟨by have h := (Finset.mem_Icc.mp h₃).1; omega,h₂ d hd⟩

theorem trans_pair_inj (N r : ℕ) :
    Set.InjOn (fun p : Finset ℕ × ℕ => translated p.1 p.2) (pairedPool N r : Set _) := by
  intro p hp s hs h
  have hp0 : 0 ∈ p.1 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).2
  have hs0 : 0 ∈ s.1 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hs).1).1).2
  have hMin := min_of_translated p.1 p.2 hp0
  have hMin' := min_of_translated s.1 s.2 hs0
  change translated p.1 p.2 = translated s.1 s.2 at h
  have h₂ : p.2 = s.2 := by
    rw [← hMin,← hMin']
    congr 1
  have h₁ : p.1 = s.1 := by
    rw [← translate_anchor_inverse p.1 p.2,← translate_anchor_inverse s.1 s.2,h,h₂]
  exact Prod.ext h₁ h₂

theorem trans_pair_surj (N r : ℕ) (hr : 0 < r) (S : Finset ℕ) (hs : S ∈ (Finset.Icc 1 N).powersetCard r) :
    ∃ p ∈ pairedPool N r, translated p.1 p.2 = S := by
  obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hs
  have hne : S.Nonempty := Finset.card_pos.mp (by rwa [hcard])
  let a := S.min' hne
  let D := anchor S a
  have ha : a ∈ S := Finset.min'_mem _ _
  have haB := Finset.mem_Icc.mp (hsub ha)
  have hmin : ∀ d ∈ S, a ≤ d := fun _ hd => Finset.min'_le _ _ hd
  have h_inv := anchor_translate_inverse S a hmin
  refine ⟨(D,a),?_,h_inv⟩
  apply Finset.mem_filter.mpr
  constructor
  · apply Finset.mem_product.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_,(anchor_card S a hmin).trans hcard⟩,?_⟩,
      hsub ha⟩
    · intro d hd
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hd
      exact Finset.mem_range.mpr (by have ht := (Finset.mem_Icc.mp (hsub hx)).2; omega)
    · exact Finset.mem_image.mpr ⟨a,ha,Nat.sub_self _⟩
  · intro d hd
    have h : d+a ∈ D.image (·+a) := Finset.mem_image.mpr ⟨d,hd,rfl⟩
    rw [show D.image (·+a) = S from h_inv] at h
    exact (Finset.mem_Icc.mp (hsub h)).2

theorem gallagher_deanchor_pairs (N r : ℕ) (hr : 0 < r) :
    (∑ S ∈ (Finset.Icc 1 N).powersetCard r, singularSeries S) =
      ∑ p ∈ pairedPool N r, singularSeries p.1 := by
  symm
  apply Finset.sum_bij (fun p _ => translated p.1 p.2)
  · exact trans_pair_mem N r
  · intro p hp q hq he
    exact trans_pair_inj N r hp hq he
  · intro S hs
    obtain ⟨p,hp,h⟩ := trans_pair_surj N r hr S hs
    exact ⟨p,hp,h⟩
  · intro p _
    exact (singular_translate p.1 p.2).symm

#print axioms gallagher_deanchor_pairs

def diameter (D : Finset ℕ) : ℕ := D.sup id

theorem gallagher_deanchor (N r : ℕ) (hr : 0 < r) :
    (∑ S ∈ (Finset.Icc 1 N).powersetCard r, singularSeries S) =
      ∑ D ∈ anchoredPool N r, ((N-diameter D:ℕ):ℝ)*singularSeries D := by
  rw [gallagher_deanchor_pairs N r hr]
  unfold pairedPool
  rw [Finset.sum_filter,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro D hD
  have hq (a : ℕ) : (∀ d ∈ D, d+a ≤ N) ↔ diameter D+a ≤ N := by
    have h0 : 0 ∈ D := (Finset.mem_filter.mp hD).2
    constructor
    · intro h
      have ha : a ≤ N := by simpa using h 0 h0
      have hsup : diameter D ≤ N-a := Finset.sup_le_iff.mpr (fun d hd => by change d ≤ N-a; have := h d hd; omega)
      omega
    · intro h d hd
      have hsup : d ≤ diameter D := Finset.le_sup (f := id) hd
      omega
  simp_rw [hq]
  rw [← Finset.sum_filter]
  have hset : (Finset.Icc 1 N).filter (fun a => diameter D+a ≤ N) =
      Finset.Icc 1 (N-diameter D) := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_Icc]
    omega
  rw [hset,Finset.sum_const,Nat.card_Icc,nsmul_eq_mul]
  simp

#print axioms gallagher_deanchor


def shapeWeight (B r : ℕ) (t : ℝ) : ℝ :=
    ∑ D ∈ anchoredPool B r, max 0 (t-diameter D) * singularSeries D

def singularSum (N r : ℕ) : ℝ :=
    ∑ S ∈ (Finset.Icc 1 N).powersetCard r, singularSeries S

theorem anchoredPool_mono (r : ℕ) {A B : ℕ} (h : A ≤ B) :
    anchoredPool A r ⊆ anchoredPool B r := by
  intro D hD
  obtain ⟨⟨hsub,hcard⟩,h0⟩ := (Finset.mem_filter.mp hD).imp_left (Finset.mem_powersetCard.mp)
  exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsub.trans (Finset.range_mono h),hcard⟩,h0⟩

theorem shapeWeight_integer (B r N : ℕ) (hr : 0 < r) (hNB : N ≤ B) :
    shapeWeight B r (N:ℝ) = singularSum N r := by
  unfold shapeWeight singularSum
  rw [gallagher_deanchor _ _ hr]
  have hpoint (D : Finset ℕ) : (((N-diameter D:ℕ):ℝ)) = max 0 ((N:ℝ)-diameter D) := by
    by_cases h : diameter D ≤ N
    · rw [Nat.cast_sub h,max_eq_right (sub_nonneg.mpr (by exact_mod_cast h))]
    · have h' : N ≤ diameter D := (Nat.lt_of_not_ge h).le
      rw [Nat.sub_eq_zero_of_le h',Nat.cast_zero,max_eq_left (sub_nonpos.mpr (by exact_mod_cast h'))]
  calc
    _ = ∑ D ∈ anchoredPool N r, max 0 ((N:ℝ)-diameter D)*singularSeries D := by
      symm
      apply Finset.sum_subset (anchoredPool_mono r hNB)
      intro D hDB hDN
      obtain ⟨⟨hsub,hcard⟩,h0⟩ := (Finset.mem_filter.mp hDB).imp_left (Finset.mem_powersetCard.mp)
      have hdiam : N ≤ diameter D := by
        by_contra! h
        apply hDN
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_powersetCard.mpr ⟨?_,hcard⟩,h0⟩
        intro d hd
        exact Finset.mem_range.mpr ((Finset.le_sup (f := id) hd).trans_lt h)
      have h' : (N:ℝ) ≤ (diameter D:ℝ) := by exact_mod_cast hdiam
      rw [max_eq_left (sub_nonpos.mpr h'),zero_mul]
    _ = _ := Finset.sum_congr rfl (fun D _ => congrArg (·*singularSeries D) (hpoint D).symm)

theorem shapeWeight_mono (B r : ℕ) : Monotone (shapeWeight B r) := by
  intro t u h
  apply Finset.sum_le_sum
  intro D _
  exact mul_le_mul_of_nonneg_right (max_le_max le_rfl (sub_le_sub_right h _)) (singular_nonnegative D)

theorem bounded_shape_mass (B r : ℕ) (hr : 0 < r) (hB : 0 < B) :
    (B:ℝ)*(∑ D ∈ anchoredPool B r, singularSeries D) ≤ singularSum (2*B) r := by
  unfold singularSum
  rw [gallagher_deanchor _ _ hr, Finset.mul_sum]
  calc
    _ ≤ ∑ D ∈ anchoredPool B r, ((2*B-diameter D:ℕ):ℝ)*singularSeries D := by
      apply Finset.sum_le_sum
      intro D hD
      have hsub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hD).1).1
      have hdiam : diameter D ≤ B := Finset.sup_le_iff.mpr (fun d hd => (Finset.mem_range.mp (hsub hd)).le)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show B ≤ 2*B-diameter D by omega)) (singular_nonnegative D)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (anchoredPool_mono r (by omega)) (fun D _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (singular_nonnegative D))

#print axioms shapeWeight_integer
#print axioms bounded_shape_mass

end
end OSP.Erdos912

namespace OSP.Erdos912
open Filter Set
open scoped Topology

theorem natFloor_rel_id {t : ℕ → ℝ} (h : Tendsto t atTop atTop) :
    Tendsto (fun n : ℕ => ((⌊t n⌋₊:ℕ):ℝ)/(t n)) atTop (𝓝 1) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ (tendsto_inv_atTop_zero.comp h)
  filter_upwards [h.eventually_gt_atTop 0] with n hn
  have h₁ := Nat.floor_le hn.le
  have h₂ := Nat.lt_floor_add_one (t n)
  simp only [Function.comp_apply]
  rw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr ((div_le_one hn).mpr h₁)),neg_sub,← one_div]
  apply (le_div_iff₀ hn).2
  rw [sub_mul,one_mul,div_mul_cancel₀ _ hn.ne']
  linarith only [h₂]

theorem natCeil_rel_id {t : ℕ → ℝ} (h : Tendsto t atTop atTop) :
    Tendsto (fun n : ℕ => ((⌈t n⌉₊:ℕ):ℝ)/(t n)) atTop (𝓝 1) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ (tendsto_inv_atTop_zero.comp h)
  filter_upwards [h.eventually_gt_atTop 0] with n hn
  have h₁ := Nat.le_ceil (t n)
  have h₂ := Nat.ceil_lt_add_one hn.le
  simp only [Function.comp_apply]
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ((one_le_div hn).mpr h₁)),← one_div]
  apply (le_div_iff₀ hn).2
  rw [sub_mul,one_mul,div_mul_cancel₀ _ hn.ne']
  linarith only [h₂]

theorem shapeWeight_asymptotic (GM : GallagherMean) (r : ℕ) (hr : 0 < r)
    (B : ℕ → ℕ) (t : ℕ → ℝ) (ht : Tendsto t atTop atTop)
    (hB : ∀ᶠ n in atTop, ⌈t n⌉₊ ≤ B n) :
    Tendsto (fun n => shapeWeight (B n) r (t n)/(t n)^r) atTop (𝓝 (1/(r.factorial:ℝ))) := by
  have hFL : Tendsto (fun n => ⌊t n⌋₊) atTop atTop := tendsto_nat_floor_atTop.comp ht
  have hCL : Tendsto (fun n => ⌈t n⌉₊) atTop atTop := tendsto_nat_ceil_atTop.comp ht
  have hg := GM r hr
  have hf0 := hg.comp hFL
  have hc0 := hg.comp hCL
  have hf1 := hf0.mul ((natFloor_rel_id ht).pow r)
  have hc1 := hc0.mul ((natCeil_rel_id ht).pow r)
  have hf : Tendsto (fun n => singularSum ⌊t n⌋₊ r/(t n)^r) atTop (𝓝 (1/(r.factorial:ℝ))) := by
    have hs : Tendsto (fun n => singularSum ⌊t n⌋₊ r/(⌊t n⌋₊:ℝ)^r*((⌊t n⌋₊:ℝ)/t n)^r)
        atTop (𝓝 ((1/(r.factorial:ℝ))*1^r)) := hf1
    simp only [one_pow,mul_one] at hs
    apply hs.congr'
    filter_upwards [ht.eventually_ge_atTop 2] with n hn
    have hp : (0:ℝ)<⌊t n⌋₊ := by
      have HH := Nat.lt_floor_add_one (t n)
      linarith
    rw [div_pow]
    field_simp
  have hc : Tendsto (fun n => singularSum ⌈t n⌉₊ r/(t n)^r) atTop (𝓝 (1/(r.factorial:ℝ))) := by
    have hs : Tendsto (fun n => singularSum ⌈t n⌉₊ r/(⌈t n⌉₊:ℝ)^r*((⌈t n⌉₊:ℝ)/t n)^r)
        atTop (𝓝 ((1/(r.factorial:ℝ))*1^r)) := hc1
    simp only [one_pow,mul_one] at hs
    apply hs.congr'
    filter_upwards [ht.eventually_ge_atTop 2] with n hn
    have hp : (0:ℝ)<⌈t n⌉₊ := (by linarith : 0 < t n).trans_le (Nat.le_ceil _)
    rw [div_pow]
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hf hc ?_ ?_
  · filter_upwards [hB,ht.eventually_gt_atTop 0] with n hBn hn
    have hF : ⌊t n⌋₊ ≤ B n := (Nat.floor_le_ceil _).trans hBn
    rw [← shapeWeight_integer _ _ _ hr hF]
    exact div_le_div_of_nonneg_right (shapeWeight_mono _ _ (Nat.floor_le hn.le)) (by positivity)
  · filter_upwards [hB,ht.eventually_gt_atTop 0] with n hBn hn
    rw [← shapeWeight_integer _ _ _ hr hBn]
    exact div_le_div_of_nonneg_right (shapeWeight_mono _ _ (Nat.le_ceil _)) (by positivity)

#print axioms shapeWeight_asymptotic

theorem anchoredPool_card_bound (B r : ℕ) : (anchoredPool B r).card ≤ B^r := by
  unfold anchoredPool
  calc
    _ ≤ ((Finset.range B).powersetCard r).card := Finset.card_filter_le _ _
    _ = B.choose r := by rw [Finset.card_powersetCard,Finset.card_range]
    _ ≤ _ := Nat.choose_le_pow _ _

theorem shape_mass_bound (GM : GallagherMean) (r : ℕ) (hr : 0 < r)
    (B : ℕ → ℕ) (h : Tendsto B atTop atTop) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, ∑ D ∈ anchoredPool (B n) r, singularSeries D ≤ K*(B n:ℝ)^(r-1) := by
  let K0 := 1/(r.factorial:ℝ)+1
  have hK0 : 0 ≤ K0 := by unfold K0; positivity
  refine ⟨K0*2^r,by positivity,?_⟩
  have h2B : Tendsto (fun n => 2*B n) atTop atTop := by
    apply tendsto_atTop_mono _ h
    intro n
    omega
  have h0 := ((GM r hr).comp h2B).eventually_le_const (show 1/(r.factorial:ℝ) < K0 by unfold K0; linarith)
  filter_upwards [h0,h.eventually_gt_atTop 0] with n hn hb
  have hb0 : (0:ℝ)<B n := by exact_mod_cast hb
  have hmass := bounded_shape_mass (B n) r hr hb
  apply (le_of_mul_le_mul_left ?_ hb0)
  calc
    _ ≤ singularSum (2*B n) r := hmass
    _ ≤ K0*((2*B n:ℕ):ℝ)^r := (div_le_iff₀ (by positivity)).1 hn
    _ = _ := by
      push_cast
      rw [mul_pow,show (B n:ℝ)^r = (B n:ℝ)^(r-1)*(B n:ℝ) by
        conv_lhs => rw [← Nat.sub_add_cancel hr,pow_succ]]
      ring

#print axioms shape_mass_bound

end OSP.Erdos912

namespace OSP.Erdos912
open Filter Set
open scoped BigOperators Topology
noncomputable section

def phaseCount (n u v : ℕ) (D : Finset ℕ) (t : ℝ) : ℝ :=
    ∑ i ∈ (Finset.Ico u v).filter (fun i => Int.fract ((n:ℝ)/(i+2:ℕ)) ∈ Ico t 1), tupleWeight D (i+2)

def binHit (n u v : ℕ) (D : Finset ℕ) : ℝ :=
    ∑ i ∈ (Finset.Ico u v).filter (fun i => n/(i+2) = n/(i+2+diameter D)), tupleWeight D (i+2)

theorem phaseCount_le_binHit (n u v : ℕ) (D : Finset ℕ) (t : ℝ)
    (h : ∀ i ∈ Finset.Ico u v, (n:ℝ)/(i+2:ℕ)-(n:ℝ)/(i+2+diameter D:ℕ) ≤ t) :
    phaseCount n u v D (clip01 t) ≤ binHit n u v D := by
  unfold phaseCount binHit
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ =>
    Finset.prod_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg))
  intro i hi
  obtain ⟨hi0,hi1⟩ := Finset.mem_filter.mp hi
  have hp : Int.fract ((n:ℝ)/(i+2:ℕ)) ∈ Ico (0:ℝ) 1 := ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
  refine Finset.mem_filter.mpr ⟨hi0,?_⟩
  exact (reciprocal_same_bin n (i+2) (diameter D) (by omega)).2 ((h i hi0).trans ((fractional_clip_iff hp).1 hi1))

theorem binHit_le_phaseCount (n u v : ℕ) (D : Finset ℕ) (t : ℝ)
    (h : ∀ i ∈ Finset.Ico u v, t ≤ (n:ℝ)/(i+2:ℕ)-(n:ℝ)/(i+2+diameter D:ℕ)) :
    binHit n u v D ≤ phaseCount n u v D (clip01 t) := by
  unfold phaseCount binHit
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ =>
    Finset.prod_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg))
  intro i hi
  obtain ⟨hi0,hi1⟩ := Finset.mem_filter.mp hi
  have hp : Int.fract ((n:ℝ)/(i+2:ℕ)) ∈ Ico (0:ℝ) 1 := ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
  refine Finset.mem_filter.mpr ⟨hi0,?_⟩
  exact (fractional_clip_iff hp).2 ((h i hi0).trans ((reciprocal_same_bin n (i+2) (diameter D) (by omega)).1 hi1))

theorem single_cell_sandwich (n u v : ℕ) (D : Finset ℕ) (a b L X q ε : ℝ)
    (hX : 0 < X) (hL : 0 < L) (ha : 0 < a) (hab : a ≤ b) (hq : 0 ≤ q)
    (hXL : X^2=(n:ℝ)*L) (hε : q^2*L/(a^3*X) ≤ ε)
    (huv : u ≤ v) (hd : (diameter D:ℝ) ≤ q*L)
    (hm : ∀ i ∈ Finset.Ico u v, ((i+2:ℕ):ℝ)/X ∈ Icc a b)
    {E : ℝ} (hE : ∀ t ∈ Icc 0 1,
      |phaseCount n u v D t-(1-t)*singularSeries D*((v:ℝ)-u)| ≤ E) :
    profileFn (diameter D) L a*singularSeries D*((v:ℝ)-u)-
      (E+ε*singularSeries D*((v:ℝ)-u)) ≤ binHit n u v D ∧
      binHit n u v D ≤ profileFn (diameter D) L b*singularSeries D*((v:ℝ)-u)+
        (E+ε*singularSeries D*((v:ℝ)-u)) := by
  let d := diameter D
  let Ta := (d:ℝ)/(L*a^2)
  let Tb := (d:ℝ)/(L*b^2)
  have hTa : 0 ≤ Ta := by unfold Ta; positivity
  have hTb : 0 ≤ Tb := by unfold Tb; positivity
  have hSX : 0 ≤ singularSeries D := singular_nonnegative _
  have hlen : 0 ≤ (v:ℝ)-u := sub_nonneg.mpr (by exact_mod_cast huv)
  have hcoef := mul_nonneg hSX hlen
  have hUp := phaseCount_le_binHit n u v D (Ta+ε) (fun i hi =>
    (bulk_cutoff_bounds hX hL ha hq hXL (hm i hi) hd).2.trans (add_le_add (le_refl Ta) hε))
  have hLo := binHit_le_phaseCount n u v D (Tb-ε) (fun i hi =>
    (sub_le_sub_left hε Tb).trans (bulk_cutoff_bounds hX hL ha hq hXL (hm i hi) hd).1)
  have hUpE := (abs_le.mp (hE (clip01 (Ta+ε)) (clip01_bounds _))).1
  have hLoE := (abs_le.mp (hE (clip01 (Tb-ε)) (clip01_bounds _))).2
  have hcA := abs_le.mp (clip01_lipschitz (Ta+ε) Ta)
  have hcB := abs_le.mp (clip01_lipschitz (Tb-ε) Tb)
  have he0 : 0 ≤ ε := (by positivity : 0 ≤ q^2*L/(a^3*X)).trans hε
  rw [show Ta+ε-Ta=ε by ring,abs_of_nonneg he0] at hcA
  rw [show Tb-ε-Tb= -ε by ring,abs_neg,abs_of_nonneg he0] at hcB
  have hA : profileFn d L a-ε ≤ 1-clip01 (Ta+ε) := by
    have h := one_sub_clip Ta hTa
    change 1-clip01 Ta = profileFn d L a at h
    linarith only [h,hcA.2]
  have hB : 1-clip01 (Tb-ε) ≤ profileFn d L b+ε := by
    have h := one_sub_clip Tb hTb
    change 1-clip01 Tb = profileFn d L b at h
    linarith only [h,hcB.1]
  have hpA := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hSX) hlen
  have hpB := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB hSX) hlen
  constructor
  · linarith only [hpA,hUpE,hUp,show (profileFn d L a-ε)*singularSeries D*((v:ℝ)-u) =
      profileFn d L a*singularSeries D*((v:ℝ)-u)-ε*singularSeries D*((v:ℝ)-u) by ring]
  · linarith only [hpB,hLoE,hLo,show (profileFn d L b+ε)*singularSeries D*((v:ℝ)-u) =
      profileFn d L b*singularSeries D*((v:ℝ)-u)+ε*singularSeries D*((v:ℝ)-u) by ring]

#print axioms single_cell_sandwich

theorem sum_cell_bounds (B r n u v : ℕ) (a b L : ℝ) (E θ : ℝ)
    (h : ∀ D ∈ anchoredPool B r,
      profileFn (diameter D) L a*singularSeries D*((v:ℝ)-u)-
        (E + θ*singularSeries D) ≤ binHit n u v D ∧
      binHit n u v D ≤ profileFn (diameter D) L b*singularSeries D*((v:ℝ)-u)+
        (E + θ*singularSeries D)) :
    ((v:ℝ)-u)*(∑ D ∈ anchoredPool B r, profileFn (diameter D) L a*singularSeries D)-
      ((anchoredPool B r).card*E+θ*(∑ D ∈ anchoredPool B r, singularSeries D)) ≤
      (∑ D ∈ anchoredPool B r, binHit n u v D) ∧
    (∑ D ∈ anchoredPool B r, binHit n u v D) ≤
      ((v:ℝ)-u)*(∑ D ∈ anchoredPool B r, profileFn (diameter D) L b*singularSeries D)+
      ((anchoredPool B r).card*E+θ*(∑ D ∈ anchoredPool B r, singularSeries D)) := by
  have hp c : (∑ D ∈ anchoredPool B r, profileFn (diameter D) L c*singularSeries D*((v:ℝ)-u)) =
      ((v:ℝ)-u)*(∑ D ∈ anchoredPool B r, profileFn (diameter D) L c*singularSeries D) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro D _
    ring
  constructor
  · have hs := Finset.sum_le_sum (s := anchoredPool B r) (fun d hd => (h d hd).1)
    rw [Finset.sum_sub_distrib,hp,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at hs
    exact hs
  · have hs := Finset.sum_le_sum (s := anchoredPool B r) (fun d hd => (h d hd).2)
    rw [Finset.sum_add_distrib,hp,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at hs
    exact hs

#print axioms sum_cell_bounds

end
end OSP.Erdos912

namespace OSP.Erdos912
open Filter Set
open scoped Topology
noncomputable section

def anchorIndex (a : ℝ) (n : ℕ) : ℕ := ⌈a*xa n⌉₊ - 2

theorem anchorIndex_monotone (n : ℕ) : Monotone (fun a : ℝ => anchorIndex a n) := by
  intro a b h
  exact Nat.sub_le_sub_right (Nat.ceil_le_ceil (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _))) _

theorem anchorIndex_rel (a : ℝ) (ha : 0 < a) :
    Tendsto (fun n => (anchorIndex a n:ℝ)/xa n) atTop (𝓝 a) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hfrac := (tendsto_inv_atTop_zero.comp xa_tends).const_mul (2:ℝ)
  simp only [mul_zero] at hfrac
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hfrac
  filter_upwards [xa_eventually,xa_tends.eventually_ge_atTop (2/a)] with n hX hXa
  have hX0 := hX.2.1
  have hAX : 2 ≤ a*xa n := by linarith only [(div_le_iff₀ ha).1 hXa]
  have hk : 2 ≤ ⌈a*xa n⌉₊ := by exact_mod_cast hAX.trans (Nat.le_ceil _)
  have hl := Nat.le_ceil (a*xa n)
  have hh := Nat.ceil_lt_add_one (by positivity : 0 ≤ a*xa n)
  unfold anchorIndex
  rw [Nat.cast_sub hk,Real.norm_eq_abs]
  norm_num only [Nat.cast_ofNat]
  rw [show ((⌈a*xa n⌉₊:ℝ)-2)/xa n-a = ((⌈a*xa n⌉₊:ℝ)-2-a*xa n)/xa n by field_simp]
  rw [abs_div,abs_of_pos hX0]
  change |(⌈a*xa n⌉₊:ℝ)-2-a*xa n|/xa n ≤ 2*(xa n)⁻¹
  rw [← div_eq_mul_inv]
  apply div_le_div_of_nonneg_right _ hX0.le
  exact abs_le.mpr ⟨by linarith only [hl],by linarith only [hh]⟩

theorem anchorIndex_membership {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, i ∈ Finset.Ico (anchorIndex a n) (anchorIndex b n) ↔
      ((i+2:ℕ):ℝ)/xa n ∈ Ico a b := by
  filter_upwards [xa_eventually,xa_tends.eventually_ge_atTop (2/a)] with n hX hXa
  intro i
  have hX0 := hX.2.1
  have hAX : 2 ≤ a*xa n := by linarith only [(div_le_iff₀ ha).1 hXa]
  have hBX : 2 ≤ b*xa n := hAX.trans (mul_le_mul_of_nonneg_right hab hX0.le)
  have hA : 2 ≤ ⌈a*xa n⌉₊ := by exact_mod_cast hAX.trans (Nat.le_ceil _)
  have hB : 2 ≤ ⌈b*xa n⌉₊ := by exact_mod_cast hBX.trans (Nat.le_ceil _)
  have hl : anchorIndex a n ≤ i ↔ (⌈a*xa n⌉₊:ℕ) ≤ i+2 := by unfold anchorIndex; omega
  have hu : i < anchorIndex b n ↔ i+2 < (⌈b*xa n⌉₊:ℕ) := by unfold anchorIndex; omega
  rw [Finset.mem_Ico,hl,hu,Nat.ceil_le,Nat.lt_ceil]
  exact and_congr (le_div_iff₀ hX0).symm (div_lt_iff₀ hX0).symm

theorem anchorIndex_length {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun n => ((anchorIndex b n:ℝ)-(anchorIndex a n:ℝ))/xa n) atTop (𝓝 (b-a)) := by
  simpa only [sub_div] using (anchorIndex_rel b (ha.trans_le hab)).sub (anchorIndex_rel a ha)

#print axioms anchorIndex_membership
#print axioms anchorIndex_length

theorem averaged_profile_from_shapes (B r : ℕ) (L s : ℝ) (hL : 0 < L) (hs : 0 < s) :
    (∑ D ∈ anchoredPool B r, profileFn (diameter D) L s*singularSeries D) =
      shapeWeight B r (L*s^2)/(L*s^2) := by
  have h0 : 0 < L*s^2 := by positivity
  rw [shapeWeight,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro D _
  unfold profileFn
  rw [show (1-(diameter D:ℝ)/(L*s^2)) = (L*s^2-(diameter D:ℝ))/(L*s^2) by field_simp]
  by_cases hh : 0 ≤ L*s^2-(diameter D:ℝ)
  · rw [max_eq_right (div_nonneg hh h0.le),max_eq_right hh]
    ring
  · have he := le_of_not_ge hh
    rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg he h0.le),max_eq_left he]
    simp

theorem averaged_profile_limit (GM : GallagherMean) (r : ℕ) (hr : 0 < r) (B : ℕ → ℕ)
    (s : ℝ) (hs : 0 < s) (hB : ∀ᶠ n in atTop, ⌈la n*s^2⌉₊ ≤ B n) :
    Tendsto (fun n => (∑ D ∈ anchoredPool (B n) r, profileFn (diameter D) (la n) s*singularSeries D)/
      (la n)^(r-1)) atTop (𝓝 (s^(2*(r-1))/(r.factorial:ℝ))) := by
  let t := fun n => la n*s^2
  have ht : Tendsto t atTop atTop := la_tends.atTop_mul_const (by positivity)
  have hsh := shapeWeight_asymptotic GM r hr B t ht hB
  have he := hsh.mul_const (s^(2*(r-1)))
  rw [one_div_mul_eq_div] at he
  apply he.congr'
  filter_upwards [xa_eventually] with n hn
  have hL : 0 < la n := zero_lt_one.trans_le hn.1
  rw [averaged_profile_from_shapes _ _ _ _ hL hs]
  unfold t
  rw [show (la n*s^2)^r = (la n*s^2)^(r-1)*(la n*s^2) by
      conv_lhs => rw [← Nat.sub_add_cancel hr,pow_succ], mul_pow,pow_mul]
  field_simp

#print axioms averaged_profile_limit

end
end OSP.Erdos912

namespace OSP.Erdos912
open Set Filter Finset
open scoped BigOperators Topology
noncomputable section

def primes (n : ℕ) : Finset ℕ := (Finset.range (n+1)).filter Nat.Prime

def primeExponents (N : ℕ) : Finset ℕ :=
    ((primes N).image (fun p => N.factorization p)).erase 0
def exponentCount (N : ℕ) : ℕ := (primeExponents N).card

def binOf (n p : ℕ) : ℕ := n/p
def occupiedBins (n : ℕ) : Finset ℕ := (primes n).image (binOf n)
def factorialScale (n : ℕ) : ℝ := Real.sqrt ((n:ℝ)/Real.log n)

theorem mem_primes {n p : ℕ} : p ∈ primes n ↔ p ≤ n ∧ p.Prime := by simp [primes, Nat.lt_succ_iff]

theorem legendre_large {n p : ℕ} (hp : p.Prime) (hle : p ≤ n) (hlarge : n < p^2) :
    (n.factorial).factorization p = n/p := by
  have hlog : Nat.log p n < 2 := Nat.log_lt_of_lt_pow' (by decide) hlarge
  rw [Nat.factorization_factorial hp hlog]
  simp


theorem exp_on_primes (n : ℕ) :
    primeExponents n.factorial = ((primes n).image (fun p => n.factorial.factorization p)).erase 0 := by
  ext x
  simp only [primeExponents,Finset.mem_erase, Finset.mem_image,mem_primes]
  constructor
  · rintro ⟨hx,p,⟨_,hp⟩,hpv⟩
    refine ⟨hx,p,⟨?_,hp⟩,hpv⟩
    by_contra! hn
    exact hx (hpv.symm.trans (Nat.factorization_factorial_eq_zero_of_lt hn))
  · rintro ⟨hx,p,⟨hpn,hp⟩,hpv⟩
    exact ⟨hx,p,⟨hpn.trans (Nat.self_le_factorial n),hp⟩,hpv⟩

def smallPrimes (n : ℕ) : Finset ℕ := (primes n).filter (fun p => p^2 ≤ n)
def largePrimes (n : ℕ) : Finset ℕ := (primes n).filter (fun p => n < p^2)

theorem small_large_union (n : ℕ) : smallPrimes n ∪ largePrimes n = primes n := by
  ext p
  simp only [smallPrimes,largePrimes,Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (h|h) <;> exact h.1
  · intro h
    by_cases hsmall : p^2 ≤ n
    · exact Or.inl ⟨h,hsmall⟩
    · exact Or.inr ⟨h,Nat.lt_of_not_ge hsmall⟩

theorem large_image_positive (n : ℕ) :
    ((largePrimes n).image (binOf n)).erase 0 = (largePrimes n).image (binOf n) := by
  apply erase_eq_of_notMem
  simp only [Finset.mem_image,largePrimes,Finset.mem_filter,mem_primes,binOf]
  rintro ⟨p,⟨⟨hle,hp⟩,_⟩,hz⟩
  exact (Nat.div_pos hle hp.pos).ne' hz

theorem large_images_equal (n : ℕ) :
    ((largePrimes n).image (fun p => n.factorial.factorization p)).erase 0 =
      (largePrimes n).image (binOf n) := by
  have he : (largePrimes n).image (fun p => n.factorial.factorization p) =
      (largePrimes n).image (binOf n) := by
    refine Finset.image_congr fun p hp => ?_
    have hp' : p ∈ (primes n).filter (fun p => n < p^2) := hp
    obtain ⟨hP,hhi⟩ := Finset.mem_filter.mp hp'
    obtain ⟨hle,hprime⟩ := mem_primes.mp hP
    exact legendre_large hprime hle hhi
  rw [he,large_image_positive]

theorem cardinal_difference_bound (n : ℕ) :
    |(exponentCount n.factorial:ℝ)-((occupiedBins n).card:ℝ)| ≤ (smallPrimes n).card := by
  let T := (largePrimes n).image (binOf n)
  let S := ((smallPrimes n).image (fun p => n.factorial.factorization p)).erase 0
  let U := (smallPrimes n).image (binOf n)
  have hE : primeExponents n.factorial = S ∪ T := by
    have he (A B : Finset ℕ) : (A∪B).erase 0 = A.erase 0 ∪ B.erase 0 := by
      ext p
      simp [Finset.mem_union,Finset.mem_erase,and_or_left]
    rw [exp_on_primes,← small_large_union n,Finset.image_union,he,large_images_equal]
  have hO : occupiedBins n = U ∪ T := by rw [occupiedBins,← small_large_union n,Finset.image_union]
  have hc (B : Finset ℕ) (hB : B.card ≤ (smallPrimes n).card) :
      T.card ≤ (B∪T).card ∧ (B∪T).card ≤ T.card+(smallPrimes n).card :=
    ⟨card_le_card (subset_union_right), by
      have := card_union_le B T
      omega⟩
  have hs := hc S (card_erase_le.trans card_image_le)
  have hu := hc U card_image_le
  rw [exponentCount,hE,hO,abs_le]
  have hs₁ : (T.card:ℝ) ≤ (S∪T).card := by exact_mod_cast hs.1
  have hs₂ : ((S∪T).card:ℝ) ≤ T.card+(smallPrimes n).card := by exact_mod_cast hs.2
  have hu₁ : (T.card:ℝ) ≤ (U∪T).card := by exact_mod_cast hu.1
  have hu₂ : ((U∪T).card:ℝ) ≤ T.card+(smallPrimes n).card := by exact_mod_cast hu.2
  constructor <;> linarith

#print axioms cardinal_difference_bound
end
end OSP.Erdos912

namespace OSP.Erdos912
open scoped BigOperators
open Finset

def bonferroni (m n : ℕ) : ℤ := 1-∑ k ∈ Finset.range (m+1), (-1:ℤ)^k * (n.choose k:ℤ)
def occupied (n : ℕ) : ℤ := if n=0 then 0 else 1

theorem bonferroni_sandwich (m n : ℕ) :
    bonferroni (2*m) n ≤ occupied n ∧ occupied n ≤ bonferroni (2*m+1) n := by
  rcases n with _|n
  · have hs (q : ℕ) : (∑ k ∈ Finset.range (q+1), (-1:ℤ)^k * ((0:ℕ).choose k:ℤ)) = 1 := by
      rw [Finset.sum_range_succ']
      simp [Nat.choose]
    simp [bonferroni,hs,occupied]
  have h₀ : (-1:ℤ)^(2*m) = 1 := by rw [pow_mul]; norm_num
  have h₁ : (-1:ℤ)^(2*m+1) = -1 := by rw [pow_succ,h₀]; norm_num
  unfold bonferroni occupied
  simp only [Nat.succ_ne_zero,if_false,Int.alternating_sum_range_choose_eq_choose,h₀,h₁,one_mul,neg_one_mul]
  constructor <;> omega

theorem bonferroni_as_moments (m n : ℕ) :
    bonferroni m n = ∑ j ∈ Finset.range m, (-1:ℤ)^j*(n.choose (j+1):ℤ) := by
  unfold bonferroni
  rw [Finset.sum_range_succ']
  simp only [pow_zero,Nat.choose_zero_right,Nat.cast_one,one_mul,sub_add_cancel_left]
  rw [show ∀ a : ℤ, 1-(a+1) = -a from fun a => by ring,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_succ]
  ring

theorem summed_bonferroni {α : Type*} (s : Finset α) (count : α → ℕ) (m : ℕ) :
    (∑ j ∈ Finset.range (2*m), (-1:ℤ)^j*(∑ i ∈ s,(count i).choose (j+1):ℤ)) ≤
      (∑ i ∈ s, occupied (count i)) ∧
    (∑ i ∈ s, occupied (count i)) ≤
      (∑ j ∈ Finset.range (2*m+1), (-1:ℤ)^j*(∑ i ∈ s,(count i).choose (j+1):ℤ)) := by
  have h (k : ℕ) :
      (∑ j ∈ Finset.range k, (-1:ℤ)^j*(∑ i ∈ s,(count i).choose (j+1):ℤ)) =
        ∑ i ∈ s, bonferroni k (count i) := by
    simp_rw [bonferroni_as_moments]
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
  rw [h,h]
  exact ⟨Finset.sum_le_sum (fun i _ => (bonferroni_sandwich m (count i)).1),
    Finset.sum_le_sum (fun i _ => (bonferroni_sandwich m (count i)).2)⟩

#print axioms summed_bonferroni
end OSP.Erdos912

namespace OSP.Erdos912
open Finset
open scoped BigOperators ArithmeticFunction.vonMangoldt
noncomputable section
open Classical

def nonprimePowers (N : ℕ) : Finset ℕ :=
  (Finset.range (N+1)).filter (fun x => IsPrimePow x ∧ ¬ x.Prime)

theorem nonprimePowers_card (N : ℕ) :
    (nonprimePowers N).card ≤ (N.sqrt+1)*(Nat.log 2 N+1) := by
  let s := Finset.range (N.sqrt+1) ×ˢ Finset.range (Nat.log 2 N+1)
  have hSub : nonprimePowers N ⊆ s.image (fun q => q.1^q.2) := by
    intro x hx
    obtain ⟨hx0,hpow,hnp⟩ := Finset.mem_filter.mp hx
    obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).1 hpow
    have hxN : p^k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx0)
    have hk2 : 2 ≤ k := by
      by_contra! hh
      have hk1 : k=1 := by omega
      subst k
      apply hnp
      simpa using hp
    have hs : p ≤ N.sqrt := Nat.le_sqrt'.2 ((Nat.pow_le_pow_right hp.pos hk2).trans hxN)
    have hlog : k ≤ Nat.log 2 N := (Nat.le_log_iff_pow_le (by decide) (by
      have := (Nat.one_le_pow k p hp.pos).trans hxN; omega)).2
      ((Nat.pow_le_pow_left hp.two_le k).trans hxN)
    exact Finset.mem_image.mpr ⟨(p,k),Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hs),
      Finset.mem_range.mpr (Nat.lt_succ_of_le hlog)⟩,rfl⟩
  exact (Finset.card_le_card hSub).trans
    (Finset.card_image_le.trans_eq (by simp [s,Finset.card_product]))

#print axioms nonprimePowers_card
end
end OSP.Erdos912
