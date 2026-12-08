import ThracklePatchCount

namespace OSP.Thrackle
open scoped BigOperators

section Construction
variable {T O : Type*} [Fintype T] [DecidableEq T] [DecidableEq O]

abbrev Dart (T : Type*) := T × Fin 3

def nextCorner (s : Dart T) : Dart T := (s.1,s.2+1)

def rawEnds (s : Dart T) : Finset (Dart T) := {s,nextCorner s}

def Orbit (mate : Dart T → Dart T) (s : Dart T) : Finset (Dart T) := {s,mate s}

theorem orbit_mate (mate : Dart T → Dart T) (h : Function.Involutive mate) (s : Dart T) :
    Orbit mate (mate s) = Orbit mate s := by
  ext x
  simp [Orbit,h s,or_comm]

theorem orbit_eq_iff (mate : Dart T → Dart T) (h : Function.Involutive mate)
    (s t : Dart T) : Orbit mate s = Orbit mate t ↔ s = t ∨ s = mate t := by
  constructor
  · intro he
    have hm : s ∈ Orbit mate t := by rw [← he]; simp [Orbit]
    simpa [Orbit] using hm
  · rintro (rfl | rfl)
    · rfl
    · exact orbit_mate mate h _

def CornerJoin (label : Dart T → O) (mate : Dart T → Dart T) (x y : Dart T) : Prop :=
  ∃ s, x ∈ rawEnds s ∧ y ∈ rawEnds (mate s) ∧ label x = label y

theorem cornerJoin_symm (label : Dart T → O) (mate : Dart T → Dart T)
    (h : Function.Involutive mate) : Symmetric (CornerJoin label mate) := by
  intro x y he
  obtain ⟨s,hx,hy,hl⟩ := he
  exact ⟨mate s,hy,by simpa [h s] using hx,hl.symm⟩

def cornerSetoid (label : Dart T → O) (mate : Dart T → Dart T)
    (h : Function.Involutive mate) : Setoid (Dart T) where
  r := Relation.ReflTransGen (CornerJoin label mate)
  iseqv := ⟨fun _ => .refl, by
    intro x y hh
    induction hh with
    | refl => exact .refl
    | tail _ hxy ih => exact (Relation.ReflTransGen.single (cornerJoin_symm label mate h hxy)).trans ih,
    fun h1 h2 => h1.trans h2⟩

abbrev PatchV (label : Dart T → O) (mate : Dart T → Dart T)
    (h : Function.Involutive mate) :=
  Quotient (cornerSetoid label mate h)

def patchVertex (label : Dart T → O) (mate : Dart T → Dart T)
    (h : Function.Involutive mate) (x : Dart T) : PatchV label mate h := Quotient.mk _ x

theorem vertex_label_of_eq (label : Dart T → O) (mate : Dart T → Dart T)
    (h : Function.Involutive mate) {x y : Dart T}
    (he : patchVertex label mate h x = patchVertex label mate h y) :
    label x = label y := by
  have hh : Relation.ReflTransGen (CornerJoin label mate) x y := Quotient.exact he
  clear he
  induction hh with
  | refl => rfl
  | tail _ hn ih => exact ih.trans hn.choose_spec.2.2

theorem vertex_joins (label : Dart T → O) (mate : Dart T → Dart T)
    (h : Function.Involutive mate) {x y : Dart T}
    (he : CornerJoin label mate x y) : patchVertex label mate h x = patchVertex label mate h y :=
  Quotient.sound (Relation.ReflTransGen.single he)

abbrev PatchE (mate : Dart T → Dart T) := Set.range (Orbit mate)

def patchEdge (mate : Dart T → Dart T) (x : Dart T) : PatchE mate :=
  ⟨Orbit mate x, ⟨x,rfl⟩⟩

theorem edge_eq_iff (mate : Dart T → Dart T) (h : Function.Involutive mate)
    (x y : Dart T) : patchEdge mate x = patchEdge mate y ↔ x = y ∨ x = mate y := by
  exact ⟨fun hh => (orbit_eq_iff mate h x y).mp (congrArg Subtype.val hh),
    fun hh => Subtype.ext ((orbit_eq_iff mate h x y).mpr hh)⟩

noncomputable def pickRep (mate : Dart T → Dart T) (e : PatchE mate) : Dart T :=
  Classical.choose e.property

theorem edge_pickRep (mate : Dart T → Dart T) (e : PatchE mate) :
    patchEdge mate (pickRep mate e) = e := Subtype.ext (Classical.choose_spec e.property)

theorem patch_orbit_fiber (mate : Dart T → Dart T) (h : Function.Involutive mate)
    [Fintype (PatchE mate)] [DecidableEq (PatchE mate)] (s : Dart T) :
    SideFiber (fun t k => patchEdge mate (t,k)) (patchEdge mate s) = Orbit mate s := by
  ext r
  simp only [SideFiber,Finset.mem_filter,Finset.mem_univ,true_and,Orbit,Finset.mem_insert,
    Finset.mem_singleton]
  exact edge_eq_iff mate h r s

theorem image_ends_mate (label : Dart T → O) (mate : Dart T → Dart T)
    (h : Function.Involutive mate) [DecidableEq (PatchV label mate h)]
    (hs : ∀ s, (rawEnds s).image label = (rawEnds (mate s)).image label) (s : Dart T) :
    (rawEnds s).image (patchVertex label mate h) =
      (rawEnds (mate s)).image (patchVertex label mate h) := by
  ext z
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨y,hy,hly⟩ := Finset.mem_image.mp (hs s ▸ Finset.mem_image.mpr ⟨x,hx,rfl⟩)
    exact ⟨y,hy,(vertex_joins label mate h ⟨s,hx,hy,hly.symm⟩).symm⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨x,hx,hlx⟩ := Finset.mem_image.mp ((hs s).symm ▸ Finset.mem_image.mpr ⟨y,hy,rfl⟩)
    exact ⟨x,hx,vertex_joins label mate h ⟨s,hx,hy,hlx⟩⟩

def runSlot_embedding (label : Dart T → O) (mate : Dart T → Dart T)
    (h : Function.Involutive mate) (slot : Dart T → Fin 2 → Fin 8)
    (hinj : Function.Injective (fun c : Dart T × Fin 2 => (label c.1,slot c.1 c.2))) :
    (Dart T × Fin 2) ↪ PatchV label mate h × Fin 8 where
  toFun x := (patchVertex label mate h x.1,slot x.1 x.2)
  inj' := by
    intro x y he
    exact hinj (Prod.ext (vertex_label_of_eq label mate h (congrArg Prod.fst he))
      (congrArg (fun z : PatchV label mate h × Fin 8 => z.2) he))


theorem ends_eq_iff_pair {A : Type*} [DecidableEq A] {x y u v : A} (hx : x ≠ y)
    (h : ({x,y} : Finset A) = {u,v}) :
    (x = u ∧ y = v) ∨ (y = u ∧ x = v) := by
  have h1 : x = u ∨ x = v := by
    have hh : x ∈ ({u,v} : Finset A) := by rw [← h]; simp
    simpa using hh
  have h2 : y = u ∨ y = v := by
    have hh : y ∈ ({u,v} : Finset A) := by rw [← h]; simp
    simpa using hh
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact False.elim (hx (h1.trans h2.symm))
  · exact Or.inl ⟨h1,h2⟩
  · exact Or.inr ⟨h2,h1⟩
  · exact False.elim (hx (h1.trans h2.symm))

theorem count_constructed_connected_patch (label : Dart T → O) (mate : Dart T → Dart T)
    (h : Function.Involutive mate)
    (slot : Dart T → Fin 2 → Fin 8)
    (hslot : Function.Injective (fun c : Dart T × Fin 2 => (label c.1,slot c.1 c.2)))
    (hD : ∀ s, label s ≠ label (nextCorner s))
    (hs : ∀ s, (rawEnds s).image label = (rawEnds (mate s)).image label)
    (hm : ∀ s, mate s ≠ s → (mate s).1 ≠ s.1)
    (hnodup : ∀ s t, mate s = s → mate t = t →
      ((rawEnds s).image label = (rawEnds t).image label) → s = t)
    (root : Dart T) (hroot : mate root = root)
    (hConn : ∀ t : T, Relation.ReflTransGen
      (fun t u => ∃ k : Fin 3, mate (t,k) ≠ (t,k) ∧ (mate (t,k)).1 = u) root.1 t) :
    Fintype.card T ≤ 3 * (Finset.univ.filter (fun s : Dart T => mate s = s)).card := by
  classical
  let V := PatchV label mate h
  let E := PatchE mate
  let U := patchVertex label mate h
  let S := fun t k => patchEdge mate (t,k)
  let L := fun e : E => U (pickRep mate e)
  let R := fun e : E => U (nextCorner (pickRep mate e))
  have hsurr : Function.Surjective (patchEdge mate) := fun e => ⟨_,edge_pickRep mate e⟩
  letI : Fintype E := Fintype.ofSurjective _ hsurr
  have hsurv : Function.Surjective U := Quotient.mk_surjective
  letI : Fintype V := Fintype.ofSurjective _ hsurv
  have hends (s : Dart T) :
      ({L (patchEdge mate s),R (patchEdge mate s)} : Finset V) = {U s, U (nextCorner s)} := by
    let r := pickRep mate (patchEdge mate s)
    have he : patchEdge mate r = patchEdge mate s := edge_pickRep mate _
    change ({U r,U (nextCorner r)} : Finset V) = _
    rcases (edge_eq_iff mate h r s).mp he with hr | hr
    · rw [hr]
    · simpa [rawEnds,hr] using (image_ends_mate label mate h hs s).symm
  have hDist (s : Dart T) : U s ≠ U (nextCorner s) := fun he =>
    hD s (vertex_label_of_eq label mate h he)
  have hend (t : T) (k : Fin 3) :
      (L (S t k) = U (t,k) ∧ R (S t k) = U (t,k+1)) ∨
      (R (S t k) = U (t,k) ∧ L (S t k) = U (t,k+1)) := by
    have hpair := ends_eq_iff_pair (hDist (t,k)) (hends (t,k)).symm
    tauto
  have hcard (e : E) : (SideFiber S e).card = 1 ∨ (SideFiber S e).card = 2 := by
    obtain ⟨s,rfl⟩ := hsurr e
    rw [patch_orbit_fiber mate h]
    by_cases he : mate s = s
    · simp [Orbit,he]
    · simp [Orbit,he,Ne.symm he]
  have hfixed (s : Dart T) : patchEdge mate s ∈ boundaryEdges S ↔ mate s = s := by
    simp only [boundaryEdges,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [patch_orbit_fiber mate h]
    by_cases he : mate s = s
    · simp [Orbit,he]
    · simp [Orbit,he,Ne.symm he]
  have hNoLoop (e : E) (_ : e ∈ boundaryEdges S) : L e ≠ R e := by
    obtain ⟨⟨t,k⟩,rfl⟩ := hsurr e
    intro hh
    rcases hend t k with he | he
    · exact hDist (t,k) (he.1.symm.trans (hh.trans he.2))
    · exact hDist (t,k) (he.1.symm.trans (hh.symm.trans he.2))
  have hUniq (e : E) (he : e ∈ boundaryEdges S) (f : E) (hf : f ∈ boundaryEdges S)
      (hf' : ({L e,R e} : Finset V) = {L f,R f}) : e = f := by
    obtain ⟨s,rfl⟩ := hsurr e
    obtain ⟨t,rfl⟩ := hsurr f
    rw [hends,hends] at hf'
    have hh := ends_eq_iff_pair (hDist s) hf'
    have hEq : (rawEnds s).image label = (rawEnds t).image label := by
      rcases hh with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · simp [rawEnds,vertex_label_of_eq label mate h h1,vertex_label_of_eq label mate h h2]
      · simp [rawEnds,vertex_label_of_eq label mate h h1,vertex_label_of_eq label mate h h2,
          Finset.pair_comm]
    rw [hnodup s t ((hfixed s).mp he) ((hfixed t).mp hf) hEq]
  have hb : SideFiber S (patchEdge mate root) = {(root.1,root.2)} := by
    rw [patch_orbit_fiber mate h]
    simp [Orbit,hroot]
  let Rel := fun t u : T => ∃ k : Fin 3, mate (t,k) ≠ (t,k) ∧ (mate (t,k)).1 = u
  have hdual (t : T) : Relation.ReflTransGen (DualAdjacent S) root.1 t := by
    induction hConn t with
    | refl => exact .refl
    | @tail x y _ hstep ih =>
      obtain ⟨k,hk,he⟩ := hstep
      have hpair : SideFiber S (patchEdge mate (x,k)) =
          {(x,k),(y,(mate (x,k)).2)} := by
        rw [patch_orbit_fiber mate h]
        have hh : mate (x,k) = (y,(mate (x,k)).2) := Prod.ext he rfl
        rw [Orbit,hh]
      exact ih.tail ⟨_,k,_,by simpa [he] using (hm (x,k) hk).symm,hpair⟩
  let Adj := EdgeAdjacent L R
  let Reach := Relation.ReflTransGen Adj
  have hTriangle (t : T) (i j : Fin 3) : Reach (U (t,i)) (U (t,j)) := by
    have cc (k : Fin 3) : Adj (U (t,k)) (U (t,k+1)) := ⟨S t k,hend t k⟩
    fin_cases i <;> fin_cases j
    · exact .refl
    · exact .single (cc 0)
    · exact (Relation.ReflTransGen.single (cc 0)).tail (cc 1)
    · exact (Relation.ReflTransGen.single (cc 1)).tail (cc 2)
    · exact .refl
    · exact .single (cc 1)
    · exact .single (cc 2)
    · exact (Relation.ReflTransGen.single (cc 2)).tail (cc 0)
    · exact .refl
  have hReach (t : T) : ∀ k, Reach (U root) (U (t,k)) := by
    induction hConn t with
    | refl => intro k; exact hTriangle root.1 root.2 k
    | @tail x y _ hstep ih =>
      intro j
      obtain ⟨k,hk,he⟩ := hstep
      let s : Dart T := (x,k)
      have hmem : label s ∈ (rawEnds (mate s)).image label := by
        rw [← hs s]
        exact Finset.mem_image.mpr ⟨s,by simp [rawEnds],rfl⟩
      obtain ⟨z,hz,hzl⟩ := Finset.mem_image.mp hmem
      have hj : U s = U z := vertex_joins label mate h ⟨s,by simp [rawEnds],hz,hzl.symm⟩
      have hz1 : z.1 = y := by
        have hu : z = mate s ∨ z = nextCorner (mate s) := by simpa [rawEnds] using hz
        rcases hu with rfl | rfl <;> exact he
      have hr : Reach (U root) (U z) := hj ▸ ih k
      have hz' : z = (y,z.2) := Prod.ext hz1 rfl
      rw [hz'] at hr
      exact hr.trans (hTriangle y z.2 j)
  have hV (v : V) : Reach (U root) v := by
    obtain ⟨⟨t,k⟩,rfl⟩ := hsurv v
    exact hReach t k
  have ha := component_patch_count L R S (fun t k => U (t,k)) hend hcard hNoLoop hUniq
    (runSlot_embedding label mate h slot hslot) (U root) hV root.1 (patchEdge mate root)
    root.2 hb hdual
  let X := (Finset.univ.filter (fun s : Dart T => mate s = s))
  have hc : (boundaryEdges S).card = X.card := by
    apply Finset.card_bij' (fun s _ => pickRep mate s) (fun s _ => patchEdge mate s)
    · intro e he
      have h := (hfixed (pickRep mate e)).mp (by rwa [edge_pickRep mate])
      simp [X,h]
    · intro s hs
      exact (hfixed s).mpr (Finset.mem_filter.mp hs).2
    · intro e _
      exact edge_pickRep mate e
    · intro s hs
      have h' := (edge_eq_iff mate h (pickRep mate (patchEdge mate s)) s).mp
         (edge_pickRep mate _)
      simpa [(Finset.mem_filter.mp hs).2] using h'
  rwa [hc] at ha

#print axioms count_constructed_connected_patch
#print axioms runSlot_embedding
end Construction
end OSP.Thrackle
