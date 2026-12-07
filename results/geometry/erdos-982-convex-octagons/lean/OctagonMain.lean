import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
import OctagonMEC
import OctagonCyclicCaps
import OctagonQuadWitness
import OctagonGeometryInterface

open Set
namespace OSP.Octagon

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

def pointsSet (p : Fin 8 → P) (T : Finset (Fin 8)) : Set P := p '' (↑T : Set (Fin 8))

theorem sortedContactIndices :
    ∀ i j k : Fin 8, i≠j → i≠k → j≠k →
      ∃ a b c : Fin 8, a < b ∧ b < c ∧ ({i,j,k} : Finset (Fin 8)) = {a,b,c} := by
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
    ∀ k i j l : Fin 8, ccw i j l ↔ ccw (k+i) (k+j) (k+l) := by
  intro k i j l
  have hk := k.isLt
  have hi := i.isLt
  have hj := j.isLt
  have hl := l.isLt
  unfold ccw
  change ((i.val < j.val ∧ j.val < l.val) ∨ (j.val < l.val ∧ l.val < i.val) ∨ (l.val < i.val ∧ i.val < j.val)) ↔
    (((k.val+i.val)%8 < (k.val+j.val)%8 ∧ (k.val+j.val)%8 < (k.val+l.val)%8) ∨
     ((k.val+j.val)%8 < (k.val+l.val)%8 ∧ (k.val+l.val)%8 < (k.val+i.val)%8) ∨
     ((k.val+l.val)%8 < (k.val+i.val)%8 ∧ (k.val+i.val)%8 < (k.val+j.val)%8))
  omega

def rotation (p : Fin 8 → P) (k : Fin 8) : Fin 8 → P := fun i => p (k+i)

theorem convRotate {p : Fin 8 → P} (h : cyclicConvex p) (k : Fin 8) :
    cyclicConvex (rotation p k) := by
  constructor
  · intro i j he
    have hh := h.1 he
    exact add_left_cancel hh
  · intro i j l hh
    exact h.2 _ _ _ ((ccwRot k i j l).mp hh)

theorem smallRotate {p : Fin 8 → P} (h : SmallSquaredPins p) (k : Fin 8) :
    SmallSquaredPins (rotation p k) := by
  intro pin a b c d ha hb hc hd
  exact h (k+pin) (k+a) (k+b) (k+c) (k+d)
    (fun he => ha (add_left_cancel he)) (fun he => hb (add_left_cancel he))
    (fun he => hc (add_left_cancel he)) (fun he => hd (add_left_cancel he))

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
theorem normalizedCircumscribedCaps (p : Fin 8 → P) (hp : cyclicConvex p)
    (hs : SmallSquaredPins p) :
    ∃ o : P, ∃ k : Fin 8, ∃ R : ℝ,
      let f := rotation (fun i => subP (p i) o) k
      (∀ i, q (f i) ≤ R) ∧ q (f 0)=R ∧ q (f 3)=R ∧ q (f 6)=R ∧
      (0:P) ∈ convexHull ℝ ({f 0,f 3,f 6} : Set P) := by
  classical
  let v : Fin 8 → Plane := vec ∘ p
  have hn : ∃ i j, v i ≠ v j := ⟨0,1,fun h => (by decide : (0:Fin 8)≠1) (hp.1 (vecInjective h))⟩
  obtain ⟨o,ho,hsup⟩ := mecSupportPairOrTriple v hn
  let R := mecRadiusSq v o
  let f : Fin 8 → P := fun i => subP (p i) (coords o)
  have hb (i : Fin 8) : q (f i) ≤ R := by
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
  have hcontact (i : Fin 8) (h : ‖v i-o‖^2=R) : q (f i)=R := by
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
    have hF (t : Fin 8) (ht : t ∈ ({a,b,c} : Finset (Fin 8))) : q (f t)=R := by
      rw [← he] at ht
      simp only [Finset.mem_insert,Finset.mem_singleton] at ht
      rcases ht with e | e | e
      · exact e ▸ hcontact i hi
      · exact e ▸ hcontact j hj
      · exact e ▸ hcontact k hk
    obtain ⟨r,hr⟩ := tripleSupportRotates f hfconv hfsmall R hb a b c hab' hbc'
      (hF _ (by simp)) (hF _ (by simp)) (hF _ (by simp)) (by simpa [pointsSet,Set.image_insert_eq] using hull)
    rw [hr] at hull
    refine ⟨coords o,r,R,fun i => hb _,?_,?_,?_,?_⟩
    · exact hF _ (by rw [hr]; simp)
    · exact hF _ (by rw [hr]; simp)
    · exact hF _ (by rw [hr]; simp)
    · simpa [pointsSet,Set.image_insert_eq,rotation] using hull

#print axioms normalizedCircumscribedCaps
end OSP.Octagon

namespace OSP.Octagon

def edgePair (e : Fin 28) : Fin 8 × Fin 8 :=
  match e.val with
  | 0 => (0,1)
  | 1 => (0,2)
  | 2 => (0,3)
  | 3 => (0,4)
  | 4 => (0,5)
  | 5 => (0,6)
  | 6 => (0,7)
  | 7 => (1,2)
  | 8 => (1,3)
  | 9 => (1,4)
  | 10 => (1,5)
  | 11 => (1,6)
  | 12 => (1,7)
  | 13 => (2,3)
  | 14 => (2,4)
  | 15 => (2,5)
  | 16 => (2,6)
  | 17 => (2,7)
  | 18 => (3,4)
  | 19 => (3,5)
  | 20 => (3,6)
  | 21 => (3,7)
  | 22 => (4,5)
  | 23 => (4,6)
  | 24 => (4,7)
  | 25 => (5,6)
  | 26 => (5,7)
  | _ => (6,7)

theorem edgeOrientation :
    ∀ i j : Fin 8, i≠j → edgePair (edgeNumber i j) = (i,j) ∨ edgePair (edgeNumber i j) = (j,i) := by
  decide

noncomputable def encodeLengths (p : Fin 8 → P) (e : Fin 28) : ℝ :=
  lenP (p (edgePair e).1) (p (edgePair e).2)

theorem encodeCorrect (p : Fin 8 → P) {i j : Fin 8} (hij : i≠j) :
    len (encodeLengths p) i j = lenP (p i) (p j) := by
  unfold len encodeLengths
  rcases edgeOrientation i j hij with h | h
  · rw [h]
  · rw [h]; exact lenPSymm _ _

theorem capTripleFind :
    ∀ i j k : Fin 8, (i.val,j.val,k.val) ∈ CapTriples →
      ∃ a b : Fin 8,
        ((a=0 ∧ b=3) ∨ (a=3 ∧ b=6) ∨ (a=6 ∧ b=0)) ∧
        capGap a i < capGap a j ∧ capGap a j < capGap a k ∧ capGap a k ≤ capGap a b := by
  decide

theorem sqEncStrict (a b c d : P) (h : dsq a b < dsq c d) : lenP a b < lenP c d :=
  Real.sqrt_lt_sqrt (dsqNonneg _ _) h

theorem normalizedCapOrder (p : Fin 8 → P) (hp : cyclicConvex p)
    (R : ℝ) (ball : ∀ i, q (p i) ≤ R) (h0 : q (p 0)=R) (h3 : q (p 3)=R) (h6 : q (p 6)=R)
    (hull : (0:P) ∈ convexHull ℝ ({p 0,p 3,p 6} : Set P)) :
    CapOrder (encodeLengths p) := by
  have hcy : ccw 0 3 6 := Or.inl ⟨by decide,by decide⟩
  have side03 := supportHullSide (p 0) (p 3) (p 6) 0 (hp.2 _ _ _ hcy).le hull
  have side36 := supportHullSide (p 3) (p 6) (p 0) 0 (hp.2 _ _ _ (ccwCycle hcy)).le
    (by simpa only [Set.insert_comm (p 0), Set.insert_comm (p 3), Set.pair_comm] using hull)
  have side60 := supportHullSide (p 6) (p 0) (p 3) 0 (hp.2 _ _ _ (ccwCycle (ccwCycle hcy))).le
    (by simpa only [Set.insert_comm (p 0), Set.insert_comm (p 3), Set.pair_comm] using hull)
  intro i j k h
  obtain ⟨a,b,ht,hij,hjk,hkb⟩ := capTripleFind i j k h
  have hneij : i≠j := fun e => (lt_irrefl _) (e ▸ hij)
  have hnejk : j≠k := fun e => (lt_irrefl _) (e ▸ hjk)
  have hneik : i≠k := fun e => (lt_irrefl _) (e ▸ hij.trans hjk)
  rw [encodeCorrect p hneij,encodeCorrect p hnejk,encodeCorrect p hneik]
  have C := capGeometry p hp a b i j k R
  have hsq : dsq (p i) (p j) < dsq (p i) (p k) ∧
      dsq (p k) (p j) < dsq (p i) (p k) := by
    rcases ht with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact C h0 h3 (ball j) side03 hij hjk hkb
    · exact C h3 h6 (ball j) side36 hij hjk hkb
    · exact C h6 h0 (ball j) side60 hij hjk hkb
  refine ⟨sqEncStrict _ _ _ _ hsq.1,?_⟩
  rw [lenPSymm (p j) (p k)]
  exact sqEncStrict _ _ _ _ hsq.2

theorem encodedQuadOrder (p : Fin 8 → P) (hp : cyclicConvex p) :
    QuadOrder (encodeLengths p) := by
  intro i j k l hij hjk hkl
  rw [encodeCorrect p hij.ne,encodeCorrect p hkl.ne,encodeCorrect p (hij.trans hjk).ne,
    encodeCorrect p (hjk.trans hkl).ne,encodeCorrect p (hij.trans (hjk.trans hkl)).ne,
    encodeCorrect p hjk.ne]
  exact quadOrderCyclic p hp i j k l hij hjk hkl

theorem encodedWitness (p : Fin 8 → P) (hp : cyclicConvex p) :
    OneWitnessEachSide (encodeLengths p) := by
  intro j k a b h1 h2 h3 h4 h5 h6 h7
  rw [encodeCorrect p h2,encodeCorrect p h3,encodeCorrect p h4,encodeCorrect p h5]
  exact oneWitnessCyclic p hp j k a b h1 h2 h3 h4 h5 h6 h7

theorem sqSmallToEncoded (p : Fin 8 → P) (hs : SmallSquaredPins p) :
    SmallPins (encodeLengths p) := by
  intro pin a b c d ha hb hc hd
  rw [encodeCorrect p ha.symm, encodeCorrect p hb.symm, encodeCorrect p hc.symm, encodeCorrect p hd.symm]
  have h := hs pin a b c d ha hb hc hd
  simp only [lenP]
  rcases h with h | h | h | h | h | h
  · exact Or.inl (congrArg Real.sqrt h)
  · exact Or.inr (Or.inl (congrArg Real.sqrt h))
  · exact Or.inr (Or.inr (Or.inl (congrArg Real.sqrt h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg Real.sqrt h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (congrArg Real.sqrt h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (congrArg Real.sqrt h)))))

/-- The eight-point instance in strict cyclic order: one pin sees four actual distinct distances. -/
theorem erdos982_octagon (p : Fin 8 → P) (hp : cyclicConvex p) :
    ∃ pin a b c d : Fin 8, a≠pin ∧ b≠pin ∧ c≠pin ∧ d≠pin ∧
      lenP (p pin) (p a) ≠ lenP (p pin) (p b) ∧
      lenP (p pin) (p a) ≠ lenP (p pin) (p c) ∧
      lenP (p pin) (p a) ≠ lenP (p pin) (p d) ∧
      lenP (p pin) (p b) ≠ lenP (p pin) (p c) ∧
      lenP (p pin) (p b) ≠ lenP (p pin) (p d) ∧
      lenP (p pin) (p c) ≠ lenP (p pin) (p d) := by
  have hbad : ¬ SmallSquaredPins p := by
    intro h
    obtain ⟨o,k,R,ball,h0,h3,h6,hull⟩ := normalizedCircumscribedCaps p hp h
    let f := rotation (fun i => subP (p i) o) k
    have htrans : cyclicConvex (fun i => subP (p i) o) := by
      refine ⟨(translateInjective o).comp hp.1,?_⟩
      intro i j l hh
      simpa only [translateTurn] using hp.2 i j l hh
    have htransSmall : SmallSquaredPins (fun i => subP (p i) o) := by
      unfold SmallSquaredPins at *
      simpa only [translateDsq] using h
    have hf : cyclicConvex f := convRotate htrans k
    exact capsForceFourDistances (encodeLengths f) (normalizedCapOrder f hf R ball h0 h3 h6 hull)
      (encodedQuadOrder f hf) (encodedWitness f hf) (sqSmallToEncoded f (smallRotate htransSmall k))
  unfold SmallSquaredPins at hbad
  push Not at hbad
  obtain ⟨pin,a,b,c,d,ha,hb,hc,hd,h1,h2,h3,h4,h5,h6⟩ := hbad
  have H (x y : Fin 8) (h : dsq (p pin) (p x) ≠ dsq (p pin) (p y)) :
      lenP (p pin) (p x) ≠ lenP (p pin) (p y) := by
    intro e
    have ee := congrArg (fun u : ℝ => u^2) e
    rw [lenPSq,lenPSq] at ee
    exact h ee
  exact ⟨pin,a,b,c,d,ha,hb,hc,hd,H _ _ h1,H _ _ h2,H _ _ h3,H _ _ h4,H _ _ h5,H _ _ h6⟩

theorem distCoord (a b : Plane) : dist a b = lenP (coords a) (coords b) := by
  have e : dist a b ^ 2 = lenP (coords a) (coords b) ^ 2 := by
    rw [lenPSq,dist_eq_norm,normCoordinates]
  have h := (sq_eq_sq_iff_abs_eq_abs _ _).mp e
  rwa [abs_of_nonneg (dist_nonneg (x := a) (y := b)),abs_of_nonneg (lenPNonneg _ _)] at h

/-- For an octagon indexed counterclockwise, strict convexity is stated by
injectivity and positive orientation of all triples in that cyclic order. -/
theorem erdos982_euclidean_octagon (p : Fin 8 → Plane) (hp : cyclicConvex (coords ∘ p)) :
    ∃ pin a b c d : Fin 8, a≠pin ∧ b≠pin ∧ c≠pin ∧ d≠pin ∧
      dist (p pin) (p a) ≠ dist (p pin) (p b) ∧
      dist (p pin) (p a) ≠ dist (p pin) (p c) ∧
      dist (p pin) (p a) ≠ dist (p pin) (p d) ∧
      dist (p pin) (p b) ≠ dist (p pin) (p c) ∧
      dist (p pin) (p b) ≠ dist (p pin) (p d) ∧
      dist (p pin) (p c) ≠ dist (p pin) (p d) := by
  simp only [distCoord]
  exact erdos982_octagon (coords ∘ p) hp

#print axioms erdos982_octagon
#print axioms erdos982_euclidean_octagon
end OSP.Octagon
