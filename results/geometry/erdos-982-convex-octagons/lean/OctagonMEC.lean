import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic
import Mathlib.Analysis.Convex.Caratheodory

open Set Filter Metric
open scoped Topology InnerProductSpace
namespace OSP.Octagon
abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def mecRadiusSq {ι : Type} [Fintype ι] [Nonempty ι] (p : ι → Plane) (c : Plane) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => ‖p i-c‖ ^ 2)

theorem mecRadiusBound {ι : Type} [Fintype ι] [Nonempty ι] (p : ι → Plane) (c : Plane) (i : ι) :
    ‖p i-c‖ ^ 2 ≤ mecRadiusSq p c :=
  Finset.le_sup' (fun j => ‖p j-c‖ ^ 2) (Finset.mem_univ i)

theorem mecExists {ι : Type} [Fintype ι] [Nonempty ι] (p : ι → Plane) :
    ∃ c, ∀ x, mecRadiusSq p c ≤ mecRadiusSq p x := by
  classical
  let i : ι := Classical.choice inferInstance
  let R := mecRadiusSq p (p i)
  have R0 : 0 ≤ R := (sq_nonneg ‖p i-p i‖).trans (mecRadiusBound p (p i) i)
  have hc : Continuous (mecRadiusSq p) := by
    unfold mecRadiusSq
    exact Continuous.finset_sup'_apply (f := fun (j : ι) (z : Plane) => ‖p j-z‖^2) Finset.univ_nonempty fun j _ => by fun_prop
  let K := closedBall (p i) (Real.sqrt R)
  have hi : p i ∈ K := by simp [K]
  obtain ⟨c,hcK,hmin⟩ := (isCompact_closedBall (p i) (Real.sqrt R)).exists_isMinOn ⟨_,hi⟩ hc.continuousOn
  refine ⟨c,fun x => ?_⟩
  by_cases hx : x ∈ K
  · exact hmin hx
  · have hd : Real.sqrt R < dist x (p i) := by
      exact lt_of_not_ge (fun h => hx (mem_closedBall.mpr h))
    have hq : R < ‖p i-x‖ ^ 2 := by
      rw [dist_comm,dist_eq_norm] at hd
      nlinarith [Real.sq_sqrt R0, Real.sqrt_nonneg R]
    exact (hmin hi).trans (hq.le.trans (mecRadiusBound p x i))

def mecContacts {ι : Type} [Fintype ι] [Nonempty ι] (p : ι → Plane) (c : Plane) : Set Plane :=
  p '' {i | ‖p i-c‖ ^ 2 = mecRadiusSq p c}

theorem mecCenterInHull {ι : Type} [Fintype ι] [Nonempty ι] (p : ι → Plane) (c : Plane)
    (hc : ∀ x, mecRadiusSq p c ≤ mecRadiusSq p x) :
    c ∈ convexHull ℝ (mecContacts p c) := by
  classical
  let K := convexHull ℝ (mecContacts p c)
  have hk : Convex ℝ K := convex_convexHull _ _
  have hs : (mecContacts p c).Finite := (Set.toFinite {i : ι | ‖p i-c‖ ^ 2 = mecRadiusSq p c}).image p
  have hs' : Set.Nonempty (mecContacts p c) := by
    obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => ‖p i-c‖ ^ 2)
    exact ⟨p i,i,he.symm,rfl⟩
  have hn : K.Nonempty := hs'.mono (subset_convexHull _ _)
  obtain ⟨z,hz,hmin⟩ :=
    exists_norm_eq_iInf_of_complete_convex hn (hs.isCompact_convexHull (𝕜 := ℝ)).isComplete hk c
  by_contra hc'
  have hne : z-c ≠ 0 := sub_ne_zero.mpr (fun h => hc' (Eq.mp (congrArg (fun w => w ∈ K) h) hz))
  have hzsq : 0 < ‖z-c‖^2 := pow_pos (norm_pos_iff.mpr hne) _
  have hall : ∀ i : ι, ‖p i-c‖^2 = mecRadiusSq p c → 0 < ⟪p i-c,z-c⟫_ℝ := by
    intro i hi
    have hmem : p i ∈ K := subset_convexHull ℝ _ ⟨i,hi,rfl⟩
    have hint := (norm_eq_iInf_iff_real_inner_le_zero hk hz).mp hmin (p i) hmem
    have hsarg : p i-c = (p i-z)+(z-c) := by abel
    have hcz : c-z = -(z-c) := by abel
    rw [hcz,inner_neg_left,real_inner_comm] at hint
    rw [hsarg,inner_add_left,real_inner_self_eq_norm_sq]
    linarith
  have hnbr : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i : ι, ‖p i-(c+t • (z-c))‖^2 < mecRadiusSq p c := by
    apply eventually_all.mpr
    intro i
    by_cases hi : ‖p i-c‖^2 = mecRadiusSq p c
    · let A := ⟪p i-c,z-c⟫_ℝ
      let B := ‖z-c‖ ^ 2
      have A0 : 0<A := hall i hi
      have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, t < A/B :=
        (eventually_lt_nhds (div_pos A0 hzsq)).filter_mono nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin,ev] with t ht ht'
      have t0 : 0<t := ht
      have term : t*B<A := (lt_div_iff₀ hzsq).mp ht'
      have term' : t*(t*B)<t*A := mul_lt_mul_of_pos_left term t0
      have tA : 0<t*A := mul_pos t0 A0
      have eq : p i-(c+t • (z-c)) = p i-c-t • (z-c) := by abel
      rw [eq,norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos t0,hi]
      change _ - 2 * (t*A) + (t*‖z-c‖)^2 < _
      dsimp only [B] at term'
      nlinarith only [term',tA]
    · have hi' : ‖p i-c‖^2 < mecRadiusSq p c := lt_of_le_of_ne (mecRadiusBound p c i) hi
      have hcont : ContinuousAt (fun t : ℝ => ‖p i-(c+t • (z-c))‖^2) 0 := by fun_prop
      have e : ∀ᶠ t : ℝ in 𝓝 0, ‖p i-(c+t • (z-c))‖^2 < mecRadiusSq p c :=
        hcont.eventually_lt continuousAt_const (by simpa using hi')
      exact e.filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht⟩ := hnbr.exists
  have hlt : mecRadiusSq p (c+t • (z-c)) < mecRadiusSq p c :=
    (Finset.sup'_lt_iff Finset.univ_nonempty).mpr (fun i _ => ht i)
  exact (not_lt_of_ge (hc _)) hlt

#print axioms mecExists
#print axioms mecCenterInHull
end OSP.Octagon

namespace OSP.Octagon

theorem affineIndepAtMostThree {J : Type} [Fintype J] (p : J → Plane)
    (h : AffineIndependent ℝ p) : Fintype.card J ≤ 3 := by
  classical
  rcases isEmpty_or_nonempty J with hj | hj
  · simp
  · let j : J := Classical.choice hj
    have hI := (affineIndependent_iff_linearIndependent_vsub ℝ p j).mp h
    have hb := hI.fintype_card_le_finrank
    change Fintype.card ({x : J | x ≠ j} : Set J) ≤ Module.finrank ℝ Plane at hb
    rw [Set.card_ne_eq, finrank_euclideanSpace_fin] at hb
    omega

theorem mecSupported {ι : Type} [Fintype ι] [Nonempty ι] (p : ι → Plane) :
    ∃ (c : Plane) (T : Finset Plane), (∀ x, mecRadiusSq p c ≤ mecRadiusSq p x) ∧
      ↑T ⊆ mecContacts p c ∧ c ∈ convexHull ℝ (↑T : Set Plane) ∧ T.card ≤ 3 := by
  classical
  obtain ⟨c,hc⟩ := mecExists p
  have h := mecCenterInHull p c hc
  rw [convexHull_eq_union] at h
  simp only [exists_prop, Set.mem_iUnion] at h
  obtain ⟨T,hT,hI,hh⟩ := h
  exact ⟨c,T,hc,hT,hh,by simpa using affineIndepAtMostThree ((↑) : T → Plane) hI⟩

theorem twoContactsDiameter (a b c : Plane) (hne : a≠b)
    (hm : c ∈ convexHull ℝ ({a,b} : Set Plane))
    (hr : ‖a-c‖^2=‖b-c‖^2) :
    c=(1/2:ℝ) • a + (1/2:ℝ) • b := by
  rw [convexHull_pair,segment_eq_image] at hm
  obtain ⟨t,ht,rfl⟩ := hm
  have h1 : a-((1-t) • a+t • b)=t • (a-b) := by module
  have h2 : b-((1-t) • a+t • b)=(1-t) • (b-a) := by module
  rw [h1,h2,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2),norm_sub_rev b a] at hr
  have hpos : 0<‖a-b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hsq : (t*‖a-b‖)^2=((1-t)*‖a-b‖)^2 := hr
  have hE : t*‖a-b‖=(1-t)*‖a-b‖ := by
    have hleft := mul_nonneg ht.1 hpos.le
    have hright := mul_nonneg (sub_nonneg.mpr ht.2) hpos.le
    nlinarith only [hsq,hleft,hright]
  have hEq : t=1-t := mul_right_cancel₀ hpos.ne' hE
  have he : t=1/2 := by linarith
  rw [he]
  norm_num

/-- Every nonconstant data set has either a diametral pair of contacts or a triangle of
contacts containing the center. The cover and global minimality are simultaneous. -/
theorem mecSupportPairOrTriple {ι : Type} [Fintype ι] [Nonempty ι] (p : ι → Plane)
    (hn : ∃ i j, p i ≠ p j) :
    ∃ c, (∀ x, mecRadiusSq p c ≤ mecRadiusSq p x) ∧
      ((∃ a b, a ≠ b ∧ a ∈ mecContacts p c ∧ b ∈ mecContacts p c ∧
          c=(1/2:ℝ) • a+(1/2:ℝ) • b) ∨
       (∃ a b d, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ a ∈ mecContacts p c ∧
          b ∈ mecContacts p c ∧ d ∈ mecContacts p c ∧
          c ∈ convexHull ℝ ({a,b,d} : Set Plane))) := by
  classical
  obtain ⟨c,T,hmin,hT,hc,hnum⟩ := mecSupported p
  have h0 : T.card ≠ 0 := by
    intro h
    have h' := Finset.card_eq_zero.mp h
    simp [h'] at hc
  have Rpos : 0 < mecRadiusSq p c := by
    have hR : 0 ≤ mecRadiusSq p c :=
      (sq_nonneg _).trans (mecRadiusBound p c (Classical.choice inferInstance))
    by_contra! h
    obtain ⟨i,j,hij⟩ := hn
    have atCenter (k : ι) : p k = c := by
      have he : ‖p k-c‖^2 ≤ 0 := (mecRadiusBound p c k).trans h
      have h' : ‖p k-c‖ = 0 := by nlinarith [norm_nonneg (p k-c)]
      exact sub_eq_zero.mp (norm_eq_zero.mp h')
    exact hij ((atCenter i).trans (atCenter j).symm)
  have h1 : T.card ≠ 1 := by
    intro h
    obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp h
    have he : c=a := by simpa using hc
    obtain ⟨i,hi,hai⟩ := hT (by simp : a ∈ (↑({a} : Finset Plane) : Set Plane))
    have he' : p i=c := hai.trans he.symm
    have hR : ‖p i-c‖^2 = mecRadiusSq p c := hi
    rw [he',sub_self,norm_zero,zero_pow (by decide : (2:ℕ)≠0)] at hR
    exact Rpos.ne' hR.symm
  refine ⟨c,hmin,?_⟩
  by_cases h2 : T.card=2
  · left
    obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp h2
    have ha := hT (by simp : a ∈ (↑({a,b} : Finset Plane) : Set Plane))
    have hb := hT (by simp : b ∈ (↑({a,b} : Finset Plane) : Set Plane))
    refine ⟨a,b,hab,ha,hb,twoContactsDiameter a b c hab (by simpa using hc) ?_⟩
    obtain ⟨i,hi,rfl⟩ := ha
    obtain ⟨j,hj,rfl⟩ := hb
    exact (show ‖p i-c‖^2 = mecRadiusSq p c from hi).trans (show ‖p j-c‖^2 = mecRadiusSq p c from hj).symm
  · right
    obtain ⟨a,b,d,hab,had,hbd,rfl⟩ := Finset.card_eq_three.mp (by omega : T.card=3)
    exact ⟨a,b,d,hab,had,hbd,hT (by simp),hT (by simp),hT (by simp),by simpa using hc⟩

#print axioms mecSupportPairOrTriple
#print axioms mecSupported
#print axioms twoContactsDiameter
end OSP.Octagon
