import DecagonPremises
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Set.Card

open Real
namespace OSP.Decagon

noncomputable def unitPoint (t : ℝ) : P := (cos t, sin t)

noncomputable def regularAngle (i : Fin 10) : ℝ := (i.val : ℝ) * (π/5)
noncomputable def regularPoint (i : Fin 10) : P := unitPoint (regularAngle i)

theorem chord_sq (a b : ℝ) :
    dsq (unitPoint a) (unitPoint b) = 2-2*cos (a-b) := by
  unfold dsq q ip subP unitPoint
  simp only
  rw [cos_sub]
  nlinarith only [sin_sq_add_cos_sq a, sin_sq_add_cos_sq b]

theorem turn_unit (a b c : ℝ) :
    turn (unitPoint a) (unitPoint b) (unitPoint c) =
    sin (c-b) + sin (b-a) - sin (c-a) := by
  unfold turn area2 subP unitPoint
  simp only [sin_sub]
  ring

theorem sine_factor (a b : ℝ) :
    sin a + sin b - sin (a+b) = 4*sin (a/2)*sin (b/2)*sin ((a+b)/2) := by
  have cs (x : ℝ) : 1-cos x = 2*(sin (x/2))^2 := by
    conv_lhs => rw [show x = 2*(x/2) by ring, cos_two_mul]
    nlinarith only [sin_sq_add_cos_sq (x/2)]
  have ss (x : ℝ) : sin x = 2*sin (x/2)*cos (x/2) := by
    conv_lhs => rw [show x = 2*(x/2) by ring, sin_two_mul]
  calc
    _ = sin a*(1-cos b)+sin b*(1-cos a) := by rw [sin_add]; ring
    _ = _ := by
      rw [cs a,cs b,ss a,ss b,show (a+b)/2=a/2+b/2 by ring,sin_add]
      ring

theorem angle_gap {i j : Fin 10} (h : i < j) :
    0 < regularAngle j-regularAngle i ∧ regularAngle j-regularAngle i < 2*π := by
  have hh : i.val < j.val := h
  have h₁ : (0:ℝ) < (j.val:ℝ)-(i.val:ℝ) := by
    exact sub_pos.mpr (by exact_mod_cast hh)
  have h₂ : (j.val:ℝ)-(i.val:ℝ) < 10 := by
    have r : (j.val:ℝ)<10 := by exact_mod_cast j.isLt
    have l : (0:ℝ) ≤ i.val := by positivity
    linarith
  have hπ := Real.pi_pos
  unfold regularAngle
  constructor <;> nlinarith only [hπ,h₁,h₂,
    mul_pos h₁ hπ,mul_pos (sub_pos.mpr h₂) hπ]

theorem turn_regular_sorted (a b c : Fin 10) (hab : a < b) (hbc : b < c) :
    0 < turn (regularPoint a) (regularPoint b) (regularPoint c) := by
  have h₁ := angle_gap hab
  have h₂ := angle_gap hbc
  have h₃ := angle_gap (hab.trans hbc)
  unfold regularPoint
  rw [turn_unit, add_comm, ← show (regularAngle b-regularAngle a)+(regularAngle c-regularAngle b)
      = regularAngle c-regularAngle a by ring, sine_factor]
  exact mul_pos (mul_pos (mul_pos (by norm_num)
    (sin_pos_of_pos_of_lt_pi (by linarith [h₁.1]) (by linarith [h₁.2])))
    (sin_pos_of_pos_of_lt_pi (by linarith [h₂.1]) (by linarith [h₂.2])))
    (sin_pos_of_pos_of_lt_pi (by linarith [h₃.1,h₁.1,h₂.1]) (by linarith [h₃.2,h₁.2,h₂.2]))


noncomputable def regularSquared (k : ℕ) : ℝ := 2-2*cos ((k : ℝ)*(π/5))

theorem regular_chord (i j : Fin 10) :
    dsq (regularPoint i) (regularPoint j) = regularSquared (capGap i j) := by
  unfold regularPoint
  rw [chord_sq]
  unfold regularSquared regularAngle
  have hi := i.isLt
  have hj := j.isLt
  rw [← cos_neg ((i.val : ℝ)*(π/5)-(j.val : ℝ)*(π/5))]
  simp only [neg_sub]
  by_cases h : i.val ≤ j.val
  · have eq : capGap i j + i.val = j.val := by unfold capGap; omega
    have eqR : (capGap i j : ℝ)+(i.val : ℝ)=(j.val : ℝ) := by exact_mod_cast eq
    rw [show (j.val : ℝ)*(π/5)-(i.val : ℝ)*(π/5) = (capGap i j : ℝ)*(π/5) by
      linarith only [congrArg (fun z : ℝ => z*(π/5)) eqR]]
  · have eq : capGap i j + i.val = 10+j.val := by unfold capGap; omega
    have eqR : (capGap i j : ℝ)+(i.val : ℝ)=10+(j.val : ℝ) := by exact_mod_cast eq
    rw [show (capGap i j : ℝ)*(π/5) = (j.val : ℝ)*(π/5)-(i.val : ℝ)*(π/5)+2*π by
      linarith only [congrArg (fun z : ℝ => z*(π/5)) eqR], cos_add_two_pi]

theorem regular_fold (k : ℕ) (h : k ≤ 10) : regularSquared (10-k) = regularSquared k := by
  unfold regularSquared
  rw [Nat.cast_sub h]
  norm_num only [Nat.cast_ofNat]
  have E : (10-(k:ℝ))*(π/5) = -(k:ℝ)*(π/5)+2*π := by ring
  rw [E, cos_add_two_pi, neg_mul, cos_neg]

theorem regular_increasing {i j : ℕ} (h : i < j) (hj : j ≤ 5) :
    regularSquared i < regularSquared j := by
  have hh : (i:ℝ) < (j:ℝ) := by exact_mod_cast h
  have hj' : (j:ℝ) ≤ 5 := by exact_mod_cast hj
  have hlt : (i:ℝ)*(π/5)<(j:ℝ)*(π/5) := mul_lt_mul_of_pos_right hh (by positivity)
  have hc := cos_lt_cos_of_nonneg_of_le_pi (by positivity)
    (show (j:ℝ)*(π/5) ≤ π by nlinarith only [mul_nonneg (sub_nonneg.mpr hj') pi_pos.le]) hlt
  unfold regularSquared
  linarith

theorem regular_values (i j : Fin 10) (h : i≠j) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5 ∧ dsq (regularPoint i) (regularPoint j) = regularSquared k := by
  let d := capGap i j
  have hd : 0 < d ∧ d < 10 := by
    have H := i.isLt
    have J := j.isLt
    have hne : i.val ≠ j.val := fun e => h (Fin.ext e)
    dsimp [d,capGap]
    omega
  rw [regular_chord]
  by_cases h5 : d ≤ 5
  · exact ⟨d,hd.1,h5,rfl⟩
  · exact ⟨10-d,by omega,by omega,(regular_fold d hd.2.le).symm⟩

theorem regular_convex : cyclicConvex regularPoint := by
  constructor
  · intro i j h
    by_contra hn
    obtain ⟨k,hk,hk',he⟩ := regular_values i j hn
    have hlt := regular_increasing (show 0<k by omega) hk'
    have hzero : regularSquared 0 = 0 := by simp [regularSquared]
    rw [h,show dsq (regularPoint j) (regularPoint j)=0 by simp [dsq,q,ip,subP]] at he
    linarith
  · intro i j k h
    rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact turn_regular_sorted i j k h₁ h₂
    · have hh := turn_regular_sorted j k i h₁ h₂
      unfold turn area2 subP at hh ⊢
      linarith only [hh]
    · have hh := turn_regular_sorted k i j h₁ h₂
      unfold turn area2 subP at hh ⊢
      linarith only [hh]

theorem regular_decagon_exact (i : Fin 10) :
    {d : ℝ | ∃ j : Fin 10, j≠i ∧ dsq (regularPoint i) (regularPoint j)=d} =
    regularSquared '' (Set.Icc 1 5 : Set ℕ) := by
  ext d
  constructor
  · rintro ⟨j,hj,rfl⟩
    obtain ⟨k,hk,hk',he⟩ := regular_values i j hj.symm
    exact ⟨k,⟨hk,hk'⟩,he.symm⟩
  · rintro ⟨k,⟨hk,hk'⟩,rfl⟩
    let j := advance i k
    have hg : capGap i j = k := gap_advance i (by omega)
    have hj : j ≠ i := by
      intro h
      rw [h,gap_self] at hg
      omega
    exact ⟨j,hj,(regular_chord i j).trans (congrArg regularSquared hg)⟩

#print axioms regular_decagon_exact
#print axioms regular_convex

theorem regular_decagon_ncard (i : Fin 10) :
    {d : ℝ | ∃ j : Fin 10, j≠i ∧ dsq (regularPoint i) (regularPoint j)=d}.ncard = 5 := by
  rw [regular_decagon_exact, Set.InjOn.ncard_image]
  · have H : Set.Icc (1:ℕ) 5 = ↑(Finset.Icc 1 5) := by ext k; simp
    rw [H, Set.ncard_coe_finset]
    decide
  · intro a ha b hb h
    rcases lt_trichotomy a b with h1 | h2 | h3
    · exact (ne_of_lt (regular_increasing h1 hb.2) h).elim
    · exact h2
    · exact (ne_of_lt (regular_increasing h3 ha.2) h.symm).elim

#print axioms regular_decagon_ncard
end OSP.Decagon
