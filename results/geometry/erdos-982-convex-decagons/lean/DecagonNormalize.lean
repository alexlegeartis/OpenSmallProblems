import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
import DecagonMEC
import DecagonCyclicCaps
import DecagonQuadWitness

open Set
namespace OSP.Decagon

def coords (z : Plane) : P := (z.ofLp 0,z.ofLp 1)
noncomputable def vec (z : P) : Plane := WithLp.toLp 2 ![z.1,z.2]

@[simp] theorem coordsVec (z : P) : coords (vec z)=z := by rcases z; rfl

theorem vecInjective : Function.Injective vec := by
  intro x y h
  simpa only [coordsVec] using congrArg coords h

theorem coordsSub (x y : Plane) : coords (x-y)=subP (coords x) (coords y) := rfl

noncomputable def coordLinear : Plane →ₗ[ℝ] P where
  toFun := coords
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def coordShift (o : Plane) : Plane →ᵃ[ℝ] P where
  toFun x := coords (x-o)
  linear := coordLinear
  map_vadd' p v := by
    change coordLinear (v+p-o) = coordLinear v + coordLinear (p-o)
    rw [← map_add]
    congr 1
    abel

theorem normCoordinates (x y : Plane) : ‖x-y‖ ^ 2 = dsq (coords x) (coords y) := by
  rw [← dist_eq_norm,PiLp.dist_eq_of_L2,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]
  simp only [dsq,q,ip,subP,pow_two,coords]

theorem translateDsq (a b o : P) : dsq (subP a o) (subP b o) = dsq a b := by
  simp only [dsq,q,ip,subP]; ring

theorem translateTurn (a b c o : P) : turn (subP a o) (subP b o) (subP c o) = turn a b c := by
  simp only [turn,area2,subP]; ring

theorem translateInjective (o : P) : Function.Injective (fun p : P => subP p o) := by
  intro x y h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [subP,sub_left_inj] at h1 h2
  exact Prod.ext h1 h2

def pointsSet (p : Fin 10 → P) (T : Finset (Fin 10)) : Set P := p '' (↑T : Set (Fin 10))

theorem sortedContactIndices :
    ∀ i j k : Fin 10, i≠j → i≠k → j≠k →
      ∃ a b c : Fin 10, a < b ∧ b < c ∧ ({i,j,k} : Finset (Fin 10)) = {a,b,c} := by
  intro i j k hij hik hjk
  rcases lt_or_gt_of_ne hij with hij' | hji
  · rcases lt_or_gt_of_ne hjk with hjk' | hkj
    · exact ⟨i,j,k,hij',hjk',rfl⟩
    · rcases lt_or_gt_of_ne hik with hik' | hki
      · refine ⟨i,k,j,hik',hkj,?_⟩
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · refine ⟨k,i,j,hki,hij',?_⟩
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · rcases lt_or_gt_of_ne hik with hik' | hki
    · refine ⟨j,i,k,hji,hik',?_⟩
      ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · rcases lt_or_gt_of_ne hjk with hjk' | hkj
      · refine ⟨j,k,i,hjk',hki,?_⟩
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · refine ⟨k,j,i,hkj,hji,?_⟩
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

theorem ccwRot :
    ∀ k i j l : Fin 10, ccw i j l ↔ ccw (k+i) (k+j) (k+l) := by
  intro k i j l
  have hk := k.isLt
  have hi := i.isLt
  have hj := j.isLt
  have hl := l.isLt
  unfold ccw
  change ((i.val < j.val ∧ j.val < l.val) ∨ (j.val < l.val ∧ l.val < i.val) ∨ (l.val < i.val ∧ i.val < j.val)) ↔
    (((k.val+i.val)%10 < (k.val+j.val)%10 ∧ (k.val+j.val)%10 < (k.val+l.val)%10) ∨
     ((k.val+j.val)%10 < (k.val+l.val)%10 ∧ (k.val+l.val)%10 < (k.val+i.val)%10) ∨
     ((k.val+l.val)%10 < (k.val+i.val)%10 ∧ (k.val+i.val)%10 < (k.val+j.val)%10))
  omega

def rotation (p : Fin 10 → P) (k : Fin 10) : Fin 10 → P := fun i => p (k+i)

theorem convRotate {p : Fin 10 → P} (h : cyclicConvex p) (k : Fin 10) :
    cyclicConvex (rotation p k) := by
  constructor
  · intro i j he
    have hh := h.1 he
    exact add_left_cancel hh
  · intro i j l hh
    exact h.2 _ _ _ ((ccwRot k i j l).mp hh)

theorem smallRotate {p : Fin 10 → P} (h : SmallSquaredPins p) (k : Fin 10) :
    SmallSquaredPins (rotation p k) := by
  intro pin a b c d e ha hb hc hd he
  exact h (k+pin) (k+a) (k+b) (k+c) (k+d) (k+e)
    (fun he => ha (add_left_cancel he)) (fun he => hb (add_left_cancel he))
    (fun he => hc (add_left_cancel he)) (fun he => hd (add_left_cancel he)) (fun he' => he (add_left_cancel he'))

theorem coordsHullShift (o a b c : Plane)
    (h : o ∈ convexHull ℝ ({a,b,c} : Set Plane)) :
    (0:P) ∈ convexHull ℝ ({coords (a-o),coords (b-o),coords (c-o)} : Set P) := by
  let L := coordShift o
  have hh : L o ∈ L '' convexHull ℝ ({a,b,c} : Set Plane) := ⟨o,h,rfl⟩
  rw [L.image_convexHull] at hh
  have h0 : L o=0 := by change coords (o-o)=0; rw [sub_self]; rfl
  rw [h0] at hh
  simpa [L,coordShift,Set.image_insert_eq] using hh

/-- Normalized contact information forced by a genuine MEC under the bad pin assumption. -/
theorem normalizedCircumscribedCaps (p : Fin 10 → P) (hp : cyclicConvex p)
    (hs : SmallSquaredPins p) :
    ∃ o : P, ∃ k : Fin 10, ∃ t : Bool, ∃ R : ℝ,
      let f := rotation (fun i => subP (p i) o) k
      (∀ i, q (f i) ≤ R) ∧ q (f 0)=R ∧ q (f 4)=R ∧ q (f (if t then 8 else 7))=R ∧
      (0:P) ∈ convexHull ℝ ({f 0,f 4,f (if t then 8 else 7)} : Set P) := by
  classical
  let v : Fin 10 → Plane := vec ∘ p
  have hn : ∃ i j, v i ≠ v j := ⟨0,1,fun h => (by decide : (0:Fin 10)≠1) (hp.1 (vecInjective h))⟩
  obtain ⟨o,ho,hsup⟩ := mecSupportPairOrTriple v hn
  let R := mecRadiusSq v o
  let f : Fin 10 → P := fun i => subP (p i) (coords o)
  have hb (i : Fin 10) : q (f i) ≤ R := by
    have h := mecRadiusBound v o i
    rw [normCoordinates,show coords (v i)=p i from coordsVec _] at h
    exact h
  have hfconv : cyclicConvex f := by
    refine ⟨(translateInjective (coords o)).comp hp.1,?_⟩
    intro i j k hh
    simpa only [f,translateTurn] using hp.2 i j k hh
  have hfsmall : SmallSquaredPins f := by
    unfold SmallSquaredPins at *
    simpa only [f,translateDsq] using hs
  have hcontact (i : Fin 10) (h : ‖v i-o‖^2=R) : q (f i)=R := by
    rw [normCoordinates,show coords (v i)=p i from coordsVec _] at h
    exact h
  rcases hsup with ⟨A,B,hab,⟨a,ha,ea⟩,⟨b,hb',eb⟩,hm⟩ | ⟨A,B,C,hab,hac,hbc,⟨i,hi,ei⟩,⟨j,hj,ej⟩,⟨k,hk,ek⟩,hc⟩
  · subst A; subst B
    have hne : a≠b := fun h => hab (congrArg v h)
    have hmid : addP (f a) (f b) = 0 := by
      have e1 := congrArg (fun w : Plane => w.ofLp 0) hm
      have e2 := congrArg (fun w : Plane => w.ofLp 1) hm
      apply Prod.ext
      · change (p a).1 - o.ofLp 0 + ((p b).1-o.ofLp 0)=0
        change o.ofLp 0 = (1/2:ℝ)*(coords (v a)).1+(1/2:ℝ)*(coords (v b)).1 at e1
        simp only [show coords (v a)=p a from coordsVec _,show coords (v b)=p b from coordsVec _] at e1
        linarith
      · change (p a).2 - o.ofLp 1 + ((p b).2-o.ofLp 1)=0
        change o.ofLp 1 = (1/2:ℝ)*(coords (v a)).2+(1/2:ℝ)*(coords (v b)).2 at e2
        simp only [show coords (v a)=p a from coordsVec _,show coords (v b)=p b from coordsVec _] at e2
        linarith
    rcases lt_or_gt_of_ne hne with h | h
    · exact (pairSupportImpossible f hfconv hfsmall R hb a b h (hcontact a ha) (hcontact b hb') hmid).elim
    · have hh : addP (f b) (f a)=0 := by simpa only [addP,add_comm] using hmid
      exact (pairSupportImpossible f hfconv hfsmall R hb b a h (hcontact b hb') (hcontact a ha) hh).elim
  · subst A; subst B; subst C
    obtain ⟨a,b,c,hab',hbc',he⟩ := sortedContactIndices i j k
      (fun h => hab (congrArg v h)) (fun h => hac (congrArg v h)) (fun h => hbc (congrArg v h))
    have hull : (0:P) ∈ convexHull ℝ (pointsSet f {a,b,c}) := by
      rw [← he]
      have hh := coordsHullShift o (v i) (v j) (v k) hc
      simpa [pointsSet,Set.image_insert_eq,show f i=coords (v i-o) by rw [coordsSub]; rfl,
        show f j=coords (v j-o) by rw [coordsSub]; rfl,
        show f k=coords (v k-o) by rw [coordsSub]; rfl] using hh
    have hF (t : Fin 10) (ht : t ∈ ({a,b,c} : Finset (Fin 10))) : q (f t)=R := by
      rw [← he] at ht
      simp only [Finset.mem_insert,Finset.mem_singleton] at ht
      rcases ht with e | e | e
      · exact e ▸ hcontact i hi
      · exact e ▸ hcontact j hj
      · exact e ▸ hcontact k hk
    obtain ⟨r,t,hr⟩ := tripleSupportRotates f hfconv hfsmall R hb a b c hab' hbc'
      (hF _ (by simp)) (hF _ (by simp)) (hF _ (by simp)) (by simpa [pointsSet,Set.image_insert_eq] using hull)
    rw [hr] at hull
    refine ⟨coords o,r,t,R,fun i => hb _,?_,?_,?_,?_⟩
    · exact hF _ (by rw [hr]; simp)
    · exact hF _ (by rw [hr]; simp)
    · exact hF _ (by rw [hr]; simp)
    · simpa [pointsSet,Set.image_insert_eq,rotation] using hull

#print axioms normalizedCircumscribedCaps
end OSP.Decagon
