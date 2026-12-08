import DecagonMain

open Real
namespace OSP.Decagon.Hendecagon

def ccw (i j k : Fin 11) : Prop := (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j)
def cyclicConvex (p : Fin 11 → P) : Prop :=
  Function.Injective p ∧ ∀ i j k, ccw i j k → 0 < turn (p i) (p j) (p k)

theorem restrict_convex {p : Fin 11 → P} (hp : cyclicConvex p) :
    OSP.Decagon.cyclicConvex (p ∘ Fin.castSucc) := by
  refine ⟨hp.1.comp (Fin.castSucc_injective 10),?_⟩
  intro i j k h
  exact hp.2 i.castSucc j.castSucc k.castSucc h

def capGap (a x : Fin 11) : ℕ := (x.val+11-a.val)%11

def advance (a : Fin 11) (k : ℕ) : Fin 11 := Fin.ofNat 11 (a.val+k)

theorem gap_advance (a : Fin 11) {k : ℕ} (hk : k<11) :
    capGap a (advance a k) = k := by
  have ha := a.isLt
  change (((a.val+k)%11)+11-a.val)%11 = k
  omega

theorem gap_self (a : Fin 11) : capGap a a = 0 := by
  unfold capGap
  omega

noncomputable def regularAngle (i : Fin 11) : ℝ := (i.val : ℝ) * (2*π/11)
noncomputable def regularPoint (i : Fin 11) : P := unitPoint (regularAngle i)
theorem angle_gap {i j : Fin 11} (h : i < j) :
    0 < regularAngle j-regularAngle i ∧ regularAngle j-regularAngle i < 2*π := by
  have hh : i.val < j.val := h
  have h₁ : (0:ℝ) < (j.val:ℝ)-(i.val:ℝ) := by
    exact sub_pos.mpr (by exact_mod_cast hh)
  have h₂ : (j.val:ℝ)-(i.val:ℝ) < 11 := by
    have r : (j.val:ℝ)<11 := by exact_mod_cast j.isLt
    have l : (0:ℝ) ≤ i.val := by positivity
    linarith
  have hπ := Real.pi_pos
  unfold regularAngle
  constructor <;> nlinarith only [hπ,h₁,h₂,
    mul_pos h₁ hπ,mul_pos (sub_pos.mpr h₂) hπ]

theorem turn_regular_sorted (a b c : Fin 11) (hab : a < b) (hbc : b < c) :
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


noncomputable def regularSquared (k : ℕ) : ℝ := 2-2*cos ((k : ℝ)*(2*π/11))

theorem regular_chord (i j : Fin 11) :
    dsq (regularPoint i) (regularPoint j) = regularSquared (capGap i j) := by
  unfold regularPoint
  rw [chord_sq]
  unfold regularSquared regularAngle
  have hi := i.isLt
  have hj := j.isLt
  rw [← cos_neg ((i.val : ℝ)*(2*π/11)-(j.val : ℝ)*(2*π/11))]
  simp only [neg_sub]
  by_cases h : i.val ≤ j.val
  · have eq : capGap i j + i.val = j.val := by unfold capGap; omega
    have eqR : (capGap i j : ℝ)+(i.val : ℝ)=(j.val : ℝ) := by exact_mod_cast eq
    rw [show (j.val : ℝ)*(2*π/11)-(i.val : ℝ)*(2*π/11) = (capGap i j : ℝ)*(2*π/11) by
      linarith only [congrArg (fun z : ℝ => z*(2*π/11)) eqR]]
  · have eq : capGap i j + i.val = 11+j.val := by unfold capGap; omega
    have eqR : (capGap i j : ℝ)+(i.val : ℝ)=11+(j.val : ℝ) := by exact_mod_cast eq
    rw [show (capGap i j : ℝ)*(2*π/11) = (j.val : ℝ)*(2*π/11)-(i.val : ℝ)*(2*π/11)+2*π by
      linarith only [congrArg (fun z : ℝ => z*(2*π/11)) eqR], cos_add_two_pi]

theorem regular_fold (k : ℕ) (h : k ≤ 11) : regularSquared (11-k) = regularSquared k := by
  unfold regularSquared
  rw [Nat.cast_sub h]
  norm_num only [Nat.cast_ofNat]
  have E : (11-(k:ℝ))*(2*π/11) = -(k:ℝ)*(2*π/11)+2*π := by ring
  rw [E, cos_add_two_pi, neg_mul, cos_neg]

theorem regular_increasing {i j : ℕ} (h : i < j) (hj : j ≤ 5) :
    regularSquared i < regularSquared j := by
  have hh : (i:ℝ) < (j:ℝ) := by exact_mod_cast h
  have hj' : (j:ℝ) ≤ 5 := by exact_mod_cast hj
  have hlt : (i:ℝ)*(2*π/11)<(j:ℝ)*(2*π/11) := mul_lt_mul_of_pos_right hh (by positivity)
  have hc := cos_lt_cos_of_nonneg_of_le_pi (by positivity)
    (show (j:ℝ)*(2*π/11) ≤ π by nlinarith only [mul_nonneg (show (0:ℝ) ≤ 11-2*(j:ℝ) by linarith) pi_pos.le]) hlt
  unfold regularSquared
  linarith

theorem regular_values (i j : Fin 11) (h : i≠j) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5 ∧ dsq (regularPoint i) (regularPoint j) = regularSquared k := by
  let d := capGap i j
  have hd : 0 < d ∧ d < 11 := by
    have H := i.isLt
    have J := j.isLt
    have hne : i.val ≠ j.val := fun e => h (Fin.ext e)
    dsimp [d,capGap]
    omega
  rw [regular_chord]
  by_cases h5 : d ≤ 5
  · exact ⟨d,hd.1,h5,rfl⟩
  · exact ⟨11-d,by omega,by omega,(regular_fold d hd.2.le).symm⟩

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

theorem regular_hendecagon_exact (i : Fin 11) :
    {d : ℝ | ∃ j : Fin 11, j≠i ∧ dsq (regularPoint i) (regularPoint j)=d} =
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

#print axioms regular_hendecagon_exact
#print axioms regular_convex

theorem regular_hendecagon_ncard (i : Fin 11) :
    {d : ℝ | ∃ j : Fin 11, j≠i ∧ dsq (regularPoint i) (regularPoint j)=d}.ncard = 5 := by
  rw [regular_hendecagon_exact, Set.InjOn.ncard_image]
  · have H : Set.Icc (1:ℕ) 5 = ↑(Finset.Icc 1 5) := by ext k; simp
    rw [H, Set.ncard_coe_finset]
    decide
  · intro a ha b hb h
    rcases lt_trichotomy a b with h1 | h2 | h3
    · exact (ne_of_lt (regular_increasing h1 hb.2) h).elim
    · exact h2
    · exact (ne_of_lt (regular_increasing h3 ha.2) h.symm).elim

#print axioms regular_hendecagon_ncard

theorem erdos982_euclidean_hendecagon (p : Fin 11 → Plane) (hp : cyclicConvex (coords ∘ p)) :
    ∃ pin a b c d e : Fin 11, a≠pin ∧ b≠pin ∧ c≠pin ∧ d≠pin ∧ e≠pin ∧
      dist (p pin) (p a) ≠ dist (p pin) (p b) ∧
      dist (p pin) (p a) ≠ dist (p pin) (p c) ∧
      dist (p pin) (p a) ≠ dist (p pin) (p d) ∧
      dist (p pin) (p a) ≠ dist (p pin) (p e) ∧
      dist (p pin) (p b) ≠ dist (p pin) (p c) ∧
      dist (p pin) (p b) ≠ dist (p pin) (p d) ∧
      dist (p pin) (p b) ≠ dist (p pin) (p e) ∧
      dist (p pin) (p c) ≠ dist (p pin) (p d) ∧
      dist (p pin) (p c) ≠ dist (p pin) (p e) ∧
      dist (p pin) (p d) ≠ dist (p pin) (p e) := by
  let q : Fin 10 → Plane := p ∘ Fin.castSucc
  have hq : OSP.Decagon.cyclicConvex (coords ∘ q) := restrict_convex hp
  obtain ⟨pin,a,b,c,d,e,ha,hb,hc,hd,he,D0,D1,D2,D3,D4,D5,D6,D7,D8,D9⟩ :=
    erdos982_euclidean_decagon q hq
  exact ⟨pin.castSucc,a.castSucc,b.castSucc,c.castSucc,d.castSucc,e.castSucc,
    fun h => ha (Fin.castSucc_injective 10 h), fun h => hb (Fin.castSucc_injective 10 h),
    fun h => hc (Fin.castSucc_injective 10 h), fun h => hd (Fin.castSucc_injective 10 h),
    fun h => he (Fin.castSucc_injective 10 h),D0,D1,D2,D3,D4,D5,D6,D7,D8,D9⟩

noncomputable def euclideanRegularPoint (i : Fin 11) : Plane := vec (regularPoint i)

theorem euclidean_regular_convex : cyclicConvex (coords ∘ euclideanRegularPoint) := by
  have h : coords ∘ euclideanRegularPoint = regularPoint := by
    funext i
    exact coordsVec _
  rw [h]
  exact regular_convex

theorem euclidean_regular_ncard (i : Fin 11) :
    {d : ℝ | ∃ j : Fin 11, j ≠ i ∧ dist (euclideanRegularPoint i) (euclideanRegularPoint j) = d}.ncard = 5 := by
  let S : Set ℝ := {d : ℝ | ∃ j : Fin 11, j≠i ∧ dsq (regularPoint i) (regularPoint j)=d}
  have hpoint : ∀ j, dist (euclideanRegularPoint i) (euclideanRegularPoint j) =
      Real.sqrt (dsq (regularPoint i) (regularPoint j)) := by
    intro j
    simp only [distCoord,euclideanRegularPoint,coordsVec,lenP]
  have hS : {d : ℝ | ∃ j : Fin 11, j ≠ i ∧ dist (euclideanRegularPoint i)
      (euclideanRegularPoint j) = d} = Real.sqrt '' S := by
    ext d
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨_,⟨j,hj,rfl⟩,(hpoint j).symm⟩
    · rintro ⟨u,⟨j,hj,hju⟩,rfl⟩
      exact ⟨j,hj,(hpoint j).trans (congrArg Real.sqrt hju)⟩
  rw [hS,Set.InjOn.ncard_image]
  · exact regular_hendecagon_ncard i
  · rintro u ⟨j,_,rfl⟩ v ⟨k,_,rfl⟩ h
    have hh : (√(dsq (regularPoint i) (regularPoint j))) ^ 2 =
        (√(dsq (regularPoint i) (regularPoint k))) ^ 2 :=
      congrArg (fun x : ℝ => x^2) h
    rwa [Real.sq_sqrt (dsqNonneg _ _),Real.sq_sqrt (dsqNonneg _ _)] at hh

#print axioms euclidean_regular_convex
#print axioms euclidean_regular_ncard
#print axioms erdos982_euclidean_hendecagon
end OSP.Decagon.Hendecagon
