import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import SquareGridShortNormals
import SquareGridUpper
import SquareGridPell
import SquareGridRealBase
set_option maxHeartbeats 500000
set_option linter.unnecessarySeqFocus false
namespace OSP.SquareGridReal
open OSP.SquareGridShortNormals
noncomputable section
theorem three_grid_real_lower (t0 t1 t2 : P) (ε : ℝ) (hε : 0<ε) (hε1 : ε≤1/128) :
    ∃ x e : P, ∃ L : ℝ, normsq e=1 ∧ (1/4194304:ℝ)<L*ε^2 ∧
      Miss 1 0 t0 x e L ε ∧ Miss (1/2) (root3/2) t1 x e L ε ∧
      Miss (-1/2) (root3/2) t2 x e L ε := by
  obtain ⟨n,hq,hq2⟩ := pell_den_real 128 (by decide) ε hε (by norm_num; linarith)
  let p : ℤ := (OSP.SquareGridPell.pell n).1
  let q : ℤ := (OSP.SquareGridPell.pell n).2
  let A : ℤ := 3*q-p
  let B : ℤ := 3*(p-q)
  let z0 := ivec (4*A) 2
  let zP := R (ivec A (2-B))
  let zM := R2 (ivec (-A) (-2-B))
  let Q : ℝ := q
  change 128*Q*ε≤1 at hq
  norm_num only [Nat.cast_ofNat,show (4:ℝ)*128=512 by norm_num] at hq2
  change 1<512*Q*ε at hq2
  have ⟨n0,n0',np,nm,hd,hM,dp,dm⟩ := three_exact_geometry n
  change 4*Q≤norm z0 at n0
  change norm z0<9*Q at n0'
  change norm zP<9*Q at np
  change norm zM<9*Q at nm
  change det z0 zP≠0 at hd
  change 0<normsq zM at hM
  change |det z0 zP|<5/Q at dp
  change |det z0 zM|<5/Q at dm
  have gn := pell_real n
  have hQ : 0<Q := by have h' : 1≤Q := gn.1; linarith
  have hn0 : 0<norm z0 := by linarith
  obtain ⟨x,hx0,hxP,hxM⟩ := three_start_phases z0 zP zM t0 t1 t2 hd hM
  let e : P := (-z0.2/norm z0,z0.1/norm z0)
  have ee := dot_perp z0 hn0
  change normsq e=1 ∧ dot z0 e=0 ∧ ∀ z, dot z e=det z0 z/norm z0 at ee
  let H := Q^2/32
  have hH : 0≤H := by dsimp [H]; positivity
  have budget1 (z : P) (hz : norm z<9*Q) : ε*norm z<9/128 := by
    have hn := mul_lt_mul_of_pos_left hz hε
    nlinarith
  have budget2 (z : P) (hz : |det z0 z|<5/Q) : H*|dot z e|<5/128 := by
    rw [ee.2.2,abs_div,abs_of_pos hn0]
    have hc := (lt_div_iff₀ hQ).mp hz
    have qpos : 0<Q^2 := sq_pos_of_pos hQ
    have heq : (Q^2/32)*(|det z0 z|/norm z0) < 5/128 := by
      rw [←mul_div_assoc]
      apply (div_lt_iff₀ hn0).mpr
      have hh := mul_lt_mul_of_pos_right hc hQ
      nlinarith
    exact heq
  have B0 : H*|dot z0 e|+ε*norm z0<1/8 := by rw [ee.2.1,abs_zero,mul_zero,zero_add]; linarith [budget1 _ n0']
  have BP : H*|dot zP e|+ε*norm zP<1/8 := by linarith [budget1 _ np,budget2 _ dp]
  have BM : H*|dot zM e|+ε*norm zM<1/8 := by linarith [budget1 _ nm,budget2 _ dm]
  refine ⟨point x e (-H),e,2*H,ee.1,?_,?_,?_,?_⟩
  · have hh := mul_self_lt_mul_self (by norm_num : (0:ℝ)≤1) hq2
    dsimp [H]
    nlinarith only [hh]
  · have ez : rot 1 0 (ivec (4*A) 2)=z0 := by simp [rot,z0,ivec]
    exact centered_corridor 1 0 (by norm_num) (4*A) 2 t0 x e H ε (1/8) hH hε.le
      (by rw [ez]; exact hx0) (by rwa [ez])
  · exact centered_corridor (1/2) (root3/2) (by nlinarith [root3sq]) A (2-B) t1 x e H ε (1/8) hH hε.le hxP BP
  · exact centered_corridor (-1/2) (root3/2) (by nlinarith [root3sq]) (-A) (-2-B) t2 x e H ε (1/8) hH hε.le hxM BM
theorem two_start_phases (a b t0 t1 : P) (hab : det a b≠0) :
    ∃ x, dot a (zsub x t0)=1/2 ∧ dot b (zsub x t1)=1/2 := by
  let u : P := (b.2/det a b,-b.1/det a b)
  let v : P := (-a.2/det a b,a.1/det a b)
  have u0 : dot a u=1 := by simp [dot,u]; field_simp [hab]; unfold det; ring
  have u1 : dot b u=0 := by simp [dot,u]; field_simp [hab]; ring
  have v0 : dot a v=0 := by simp [dot,v]; field_simp [hab]; ring
  have v1 : dot b v=1 := by simp [dot,v]; field_simp [hab]; unfold det; ring
  refine ⟨zadd (scl (dot a t0+1/2) u) (scl (dot b t1+1/2) v),?_,?_⟩ <;>
    simp [dot_sub,dot_add,dot_scl,u0,u1,v0,v1]

theorem two_grid_real_lower (t0 t1 : P) (ε : ℝ) (hε : 0<ε) (hε1 : ε≤1/32) :
    ∃ x e : P, ∃ L : ℝ, normsq e=1 ∧ (9/524288:ℝ)<L*ε^3 ∧
      Miss 1 0 t0 x e L ε ∧ Miss (1/2) (root3/2) t1 x e L ε := by
  obtain ⟨n,hq,hq2⟩ := pell_den_real 32 (by decide) ε hε (by norm_num; linarith)
  let p : ℤ := (OSP.SquareGridPell.pell n).1
  let q : ℤ := (OSP.SquareGridPell.pell n).2
  let Q : ℝ := q
  let P0 : ℝ := p
  let s := root3
  let z0 := ivec (3*q) p
  let z1 := R (ivec p (-q))
  change 32*Q*ε≤1 at hq
  norm_num only [Nat.cast_ofNat,show (4:ℝ)*32=128 by norm_num] at hq2
  change 1<128*Q*ε at hq2
  obtain ⟨hq0,hp0,hp1,htT⟩ := pell_real n
  change 1≤Q at hq0
  change s*Q<P0 at hp0
  change P0≤2*Q at hp1
  change (P0-s*Q)*(P0+s*Q)=1 at htT
  have hs0 : 0<s := root3pos
  have hs : s*s=3 := root3sq
  have hQ : 0<Q := by linarith
  have hP0 : 0<P0 := (mul_pos hs0 hQ).trans hp0
  let t := P0-s*Q
  let T := P0+s*Q
  have ht : 0<t := sub_pos.mpr hp0
  have hTpos : 0<T := by dsimp [T]; positivity
  have hi : t=1/T := (eq_div_iff hTpos.ne').2 htT
  have hsqt : 12*Q^2 < T^2 := by
    have hTl : 2*s*Q<T := by dsimp [T]; linarith
    have he := mul_self_lt_mul_self (show 0≤2*s*Q by positivity) hTl
    have he' : (2*s*Q)^2=12*Q^2 := by rw [mul_pow,mul_pow,pow_two s,hs]; ring
    nlinarith
  have hz : det z0 z1= -(t^2)/2 := by
    simp only [z0,z1,R,ivec,Int.cast_mul,Int.cast_ofNat,Int.cast_neg]
    change det (3*Q,P0) (rot (1/2) (s/2) (P0,-Q)) = _
    dsimp [det,rot,t]
    linear_combination (Q^2/2)*hs
  have nz : det z0 z1≠0 := by
    rw [hz]
    exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ ht.ne')) (by norm_num)
  have dBound : |det z0 z1| < 1/(24*Q^2) := by
    rw [hz,abs_div,abs_neg,abs_of_nonneg (sq_nonneg t),abs_of_pos (by norm_num : (0:ℝ)<2),hi,div_pow,one_pow]
    have hD : 0<24*Q^2 := by positivity
    apply (lt_div_iff₀ hD).2
    field_simp [hTpos.ne']
    nlinarith only [hsqt]
  have eZ0 : z0=(3*Q,P0) := by simp [z0,ivec,Q,P0]
  have eZ1 : z1=rot (1/2) (s/2) (P0,-Q) := by simp [z1,R,ivec,s,P0,Q]
  have h00 : norm z0*norm z0 = (3*Q)*(3*Q)+P0*P0 :=
    (norm_mul z0).trans (by rw [eZ0]; rfl)
  have h11 : norm z1*norm z1 = P0*P0+(-Q)*(-Q) :=
    (norm_mul z1).trans (by rw [eZ1,rot_normsq _ _ (by nlinarith)]; rfl)
  have hpSq := mul_self_le_mul_self hP0.le hp1
  have n0 : 3*Q≤norm z0 := by
    by_contra! h
    nlinarith [mul_self_lt_mul_self (norm_nonneg z0) h]
  have n0' : norm z0<4*Q := by
    by_contra! h
    nlinarith [mul_self_le_mul_self (by positivity : 0≤4*Q) h]
  have n1' : norm z1<4*Q := by
    by_contra! h
    nlinarith [mul_self_le_mul_self (by positivity : 0≤4*Q) h]
  have rn : 0<norm z0 := by linarith
  obtain ⟨x,hx0,hx1⟩ := two_start_phases z0 z1 t0 t1 nz
  let e : P := (-z0.2/norm z0,z0.1/norm z0)
  have ee := dot_perp z0 rn
  change normsq e=1 ∧ dot z0 e=0 ∧ ∀ z, dot z e=det z0 z/norm z0 at ee
  let H := 18*Q^3
  have hH : 0≤H := by dsimp [H]; positivity
  have hb : H*|dot z1 e|<1/4 := by
    rw [ee.2.2,abs_div,abs_of_pos rn,←mul_div_assoc]
    apply (div_lt_iff₀ rn).mpr
    have h := (lt_div_iff₀ (show 0<24*Q^2 by positivity)).mp dBound
    have hh := mul_lt_mul_of_pos_right h hQ
    dsimp [H]
    nlinarith
  have hBudget (z : P) (hD : H*|dot z e|≤1/4) (hN : norm z<4*Q) :
      H*|dot z e|+ε*norm z<1/2 := by
    have hh := mul_lt_mul_of_pos_left hN hε
    nlinarith
  have marginHalf (j : ℤ) : (1/2:ℝ)≤|(1/2:ℝ)-j| := by
    by_cases h : j≤0
    · have hh : (j:ℝ)≤0 := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hh : (1:ℝ)≤j := by exact_mod_cast (show (1:ℤ)≤j by omega)
      rw [abs_of_nonpos (by linarith)]; linarith
  refine ⟨point x e (-H),e,2*H,ee.1,?_,?_,?_⟩
  · have hh := pow_lt_pow_left₀ hq2 zero_le_one (show (3:ℕ)≠0 by decide)
    dsimp [H]
    nlinarith only [hh]
  · have ez : rot 1 0 (ivec (3*q) p)=z0 := by simp [rot,z0,ivec]
    exact centered_corridor 1 0 (by norm_num) (3*q) p t0 x e H ε (1/2) hH hε.le
      (by rw [ez,hx0]; exact marginHalf)
      (by rw [ez]; apply hBudget _ _ n0'; rw [ee.2.1,abs_zero,mul_zero]; norm_num)
  · exact centered_corridor (1/2) (s/2) (by nlinarith) p (-q) t1 x e H ε (1/2) hH hε.le
      (by change ∀ j : ℤ, _≤|dot z1 (zsub x t1)-j|; rw [hx1]; exact marginHalf)
      (hBudget _ hb.le n1')
theorem two_grid_real_upper (dir : ReducedDirichlet ℝ) (t0 t1 x e : P) (L ε : ℝ)
    (he : normsq e=1) (hL : 0≤L) (hε : 0<ε) (hε1 : ε≤1)
    (m0 : Miss 1 0 t0 x e L ε) (m1 : Miss (1/2) (root3/2) t1 x e L ε) :
    L*ε^3≤432 := by
  by_cases h : L*ε<6
  · have e0 := mul_le_mul_of_nonneg_right h.le (sq_nonneg ε)
    have e1 : ε^2≤1 := by nlinarith
    linarith only [show L*ε^3≤6*ε^2 by simpa [pow_succ,mul_assoc,mul_comm,mul_left_comm] using e0,
      show 6*ε^2≤6 by linarith]
  have hh : 6≤L*ε := by linarith
  obtain ⟨p0,q0,h0⟩ := all_short dir 1 0 (by norm_num) t0 x e L ε he hL hε hε1 hh m0
  obtain ⟨p1,q1,h1⟩ := all_short dir (1/2) (root3/2) (by nlinarith [root3sq]) t1 x e L ε he hL hε hε1 hh m1
  let u : OSP.SquareGridUpper.Plane := ⟨p0,q0⟩
  let v : OSP.SquareGridUpper.Plane := ⟨p1,q1⟩
  let a := ivec p0 q0
  let b := R (ivec p1 q1)
  let b' := rot (1/2) (-root3/2) (ivec p1 q1)
  let D := 2*det a b
  let D' := 2*det a b'
  have eA : rot 1 0 (ivec p0 q0)=a := by simp [rot,a,ivec]
  rw [eA] at h0
  change 1≤norm b ∧ norm b≤3/ε ∧ -2≤L*dot b e ∧ L*dot b e≤2 at h1
  obtain ⟨haA,haR,ha0,ha1⟩ := h0
  obtain ⟨hbA,hbR,hb0,hb1⟩ := h1
  have en : norm b'=norm b := by
    unfold norm
    change √(normsq (rot (1/2) (-root3/2) (ivec p1 q1))) =
      √(normsq (rot (1/2) (root3/2) (ivec p1 q1)))
    rw [rot_normsq _ _ (by nlinarith [root3sq]), rot_normsq _ _ (by nlinarith [root3sq])]
  have hN0 : OSP.SquareGridUpper.sqlen u ≠0 := by
    intro hzero
    have e := norm_mul a
    have en := square_int_norm p0 q0
    change p0*p0+q0*q0=0 at hzero
    rw [hzero,Int.cast_zero] at en
    nlinarith
  have hN1 : OSP.SquareGridUpper.sqlen v ≠0 := by
    intro hzero
    have e := norm_mul b
    change norm b*norm b = normsq (rot (1/2) (root3/2) (ivec p1 q1)) at e
    rw [rot_normsq _ _ (by nlinarith [root3sq]),square_int_norm] at e
    change p1*p1+q1*q1=0 at hzero
    rw [hzero,Int.cast_zero] at e
    nlinarith
  let I := OSP.SquareGridUpper.norm (OSP.SquareGridUpper.rotDet u v)
  have hI : I≠0 := OSP.SquareGridUpper.individual_norm_nonzero u v hN0 hN1
  have Iabs : 1 ≤ |(I:ℝ)| := by
    have hh : (0:ℤ) < |I| := abs_pos.mpr hI
    have hs : (1:ℤ) ≤ |I| := by omega
    exact_mod_cast hs
  have EqI : D*D'=(I:ℝ) := by
    simp [D,D',a,b,b',R,rot,ivec,det,I,u,v,OSP.SquareGridUpper.norm,
      OSP.SquareGridUpper.rotDet,OSP.SquareGridUpper.det,OSP.SquareGridUpper.dot]
    linear_combination (-( (p0:ℝ)*p1+q0*q1)^2)*root3sq
  have hProd : 1 ≤ |D| * |D'| := by rwa [←abs_mul,EqI]
  have d' : |D'|≤2*norm a*norm b := by
    rw [show D'=2*det a b' from rfl,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    have hh := (dot_det_bound a b').2
    rw [en] at hh
    linarith
  have d := det_bound a b e L he hL ha0 ha1 hb0 hb1
  change L*|D|≤4*(norm a+norm b) at d
  have hLo : 1 ≤ |D| * (2*norm a*norm b) :=
    hProd.trans (mul_le_mul_of_nonneg_left d' (abs_nonneg _))
  have hD := mul_le_mul_of_nonneg_right d (show 0≤2*norm a*norm b by positivity)
  have hL2 := mul_le_mul_of_nonneg_left hLo hL
  have htarget : L≤8*(norm a+norm b)*norm a*norm b := by nlinarith
  have hA : norm a*ε≤3 := (le_div_iff₀ hε).mp haR
  have hB : norm b*ε≤3 := (le_div_iff₀ hε).mp hbR
  have hsum : (norm a+norm b)*ε≤6 := by linarith
  have h0 : 0≤norm a*ε := mul_nonneg (norm_nonneg _) hε.le
  have h1 : 0≤norm b*ε := mul_nonneg (norm_nonneg _) hε.le
  have hprod := mul_le_mul hA hB h1 (by norm_num : (0:ℝ)≤3)
  have h1' := mul_le_mul hsum hprod (mul_nonneg h0 h1) (by norm_num : (0:ℝ)≤6)
  have h2' := mul_le_mul_of_nonneg_right htarget (by positivity : 0≤ε^3)
  nlinarith only [h1',h2']

def jointMiss (three : Bool) (t0 t1 t2 x e : P) (L ε : ℝ) : Prop :=
  Miss 1 0 t0 x e L ε ∧ Miss (1/2) (root3/2) t1 x e L ε ∧
    (three=true → Miss (-1/2) (root3/2) t2 x e L ε)

def goodLength (three : Bool) (t0 t1 t2 : P) (ε L : ℝ) : Prop :=
  0≤L ∧ ∀ x e : P, normsq e=1 → ¬jointMiss three t0 t1 t2 x e L ε

def visibility (three : Bool) (t0 t1 t2 : P) (ε : ℝ) : ℝ :=
  sInf {L | goodLength three t0 t1 t2 ε L}

theorem jointMiss_mono {three : Bool} {t0 t1 t2 x e : P} {a b ε : ℝ}
    (h : jointMiss three t0 t1 t2 x e b ε) (hab : a≤b) :
    jointMiss three t0 t1 t2 x e a ε := by
  exact ⟨fun t h0 hh p q => h.1 t h0 (hh.trans hab) p q,
    fun t h0 hh p q => h.2.1 t h0 (hh.trans hab) p q,
    fun h' t h0 hh p q => h.2.2 h' t h0 (hh.trans hab) p q⟩

theorem bounds_at_inf (three : Bool) (t0 t1 t2 : P) (L₀ L₁ ε : ℝ)
    (_hL₁ : 0≤L₁) (up : ∀ L, L₁<L → goodLength three t0 t1 t2 ε L)
    (low : ∃ x e L, normsq e=1 ∧ L₀<L ∧ jointMiss three t0 t1 t2 x e L ε) :
    L₀<visibility three t0 t1 t2 ε ∧ visibility three t0 t1 t2 ε≤L₁ := by
  let S := {L | goodLength three t0 t1 t2 ε L}
  have hn : S.Nonempty := ⟨L₁+1,up _ (by linarith)⟩
  have hb : BddBelow S := ⟨0,fun _ h => h.1⟩
  obtain ⟨x,e,L,he,hstrict,hm⟩ := low
  constructor
  · apply hstrict.trans_le
    apply le_csInf hn
    intro b hb'
    by_contra! hn
    exact hb'.2 x e he (jointMiss_mono hm hn.le)
  · apply le_of_forall_gt_imp_ge_of_dense
    intro b h
    exact csInf_le hb (up b h)

theorem three_upper_visibility (dir : ReducedDirichlet ℝ) (t0 t1 t2 : P) (ε : ℝ)
    (hε : 0<ε) (hε1 : ε≤1) :
    visibility true t0 t1 t2 ε≤125/ε^2 := by
  have hδ : 0<ε^2 := sq_pos_of_pos hε
  have hG (L : ℝ) (h : 125/ε^2<L) : goodLength true t0 t1 t2 ε L := by
    have hL := (div_lt_iff₀ hδ).mp h
    refine ⟨(by nlinarith),?_⟩
    intro x e he hm
    have H := three_grid_real_upper dir t0 t1 t2 x e L ε he (by nlinarith) hε hε1 hm.1 hm.2.1 (hm.2.2 rfl)
    nlinarith
  apply le_of_forall_gt_imp_ge_of_dense
  intro b h
  exact csInf_le (show BddBelow {L | goodLength true t0 t1 t2 ε L} from ⟨0,fun _ hh => hh.1⟩) (hG b h)

theorem square_grid_visibility_full (dir : ReducedDirichlet ℝ) (t0 t1 t2 : P) :
    (∀ ε : ℝ, 0<ε → ε≤1/32 →
      (9/524288:ℝ)/ε^3<visibility false t0 t1 t2 ε ∧ visibility false t0 t1 t2 ε≤432/ε^3) ∧
    (∀ ε : ℝ, 0<ε → ε≤1/128 →
      (1/4194304:ℝ)/ε^2<visibility true t0 t1 t2 ε ∧ visibility true t0 t1 t2 ε≤125/ε^2) ∧
    (∀ ε : ℝ, 0<ε → ε≤1 → visibility true t0 t1 t2 ε≤125/ε^2) := by
  refine ⟨?_,?_,three_upper_visibility dir t0 t1 t2⟩
  · intro ε hε hε'
    have hδ : 0<ε^3 := by positivity
    apply bounds_at_inf false t0 t1 t2 _ _ ε (by positivity)
    · intro L h
      have hL := (div_lt_iff₀ hδ).mp h
      refine ⟨(by nlinarith),?_⟩
      intro x e he hm
      have H := two_grid_real_upper dir t0 t1 x e L ε he (by nlinarith) hε (by linarith) hm.1 hm.2.1
      linarith
    · obtain ⟨x,e,L,he,hL,h0,h1⟩ := two_grid_real_lower t0 t1 ε hε hε'
      exact ⟨x,e,L,he,(div_lt_iff₀ hδ).mpr hL,h0,h1,fun h => by cases h⟩
  · intro ε hε hε'
    have hδ : 0<ε^2 := sq_pos_of_pos hε
    apply bounds_at_inf true t0 t1 t2 _ _ ε (by positivity)
    · intro L h
      have hL := (div_lt_iff₀ hδ).mp h
      refine ⟨(by nlinarith),?_⟩
      intro x e he hm
      have H := three_grid_real_upper dir t0 t1 t2 x e L ε he (by nlinarith) hε (by linarith) hm.1 hm.2.1 (hm.2.2 rfl)
      nlinarith
    · obtain ⟨x,e,L,he,hL,h0,h1,h2⟩ := three_grid_real_lower t0 t1 t2 ε hε hε'
      exact ⟨x,e,L,he,(div_lt_iff₀ hδ).mpr hL,h0,h1,fun _=>h2⟩
end
end OSP.SquareGridReal
#print axioms OSP.SquareGridReal.square_grid_visibility_full
