import ThracklePatchConstruct

namespace OSP.Thrackle
open scoped BigOperators

section Components
variable {T O : Type*} [Fintype T] [DecidableEq T] [DecidableEq O]

def PatchAdj (mate : Dart T → Dart T) (t u : T) : Prop :=
  ∃ k : Fin 3, mate (t,k) ≠ (t,k) ∧ (mate (t,k)).1 = u

theorem patchAdj_symm (mate : Dart T → Dart T) (h : Function.Involutive mate) :
    Symmetric (PatchAdj mate) := by
  intro t u ha
  obtain ⟨k,hk,he⟩ := ha
  let j := (mate (t,k)).2
  have e1 : (u,j) = mate (t,k) := Prod.ext he.symm rfl
  have e2 : mate (u,j) = (t,k) := by rw [e1,h (t,k)]
  refine ⟨j,?_,by rw [e2]⟩
  intro hh
  exact hk (e1.symm.trans (hh.symm.trans e2))

def componentSetoid (mate : Dart T → Dart T) (h : Function.Involutive mate) : Setoid T where
  r := Relation.ReflTransGen (PatchAdj mate)
  iseqv := ⟨fun _ => .refl, by
    intro x y hh
    induction hh with
    | refl => exact .refl
    | tail _ h' ih => exact (Relation.ReflTransGen.single (patchAdj_symm mate h h')).trans ih,
    fun hx hy => hx.trans hy⟩

theorem all_patch_triangles_le_three_boundary (label : Dart T → O) (mate : Dart T → Dart T)
    (h : Function.Involutive mate) (slot : Dart T → Fin 2 → Fin 8)
    (hslot : Function.Injective (fun c : Dart T × Fin 2 => (label c.1,slot c.1 c.2)))
    (hD : ∀ s, label s ≠ label (nextCorner s))
    (hs : ∀ s, (rawEnds s).image label = (rawEnds (mate s)).image label)
    (hm : ∀ s, mate s ≠ s → (mate s).1 ≠ s.1)
    (hnodup : ∀ s t, mate s = s → mate t = t →
      ((rawEnds s).image label = (rawEnds t).image label) → s = t)
    (hboundary : ∀ t, ∃ s : Dart T, mate s = s ∧ Relation.ReflTransGen (PatchAdj mate) s.1 t) :
    Fintype.card T ≤ 3 * (Finset.univ.filter (fun s : Dart T => mate s = s)).card := by
  classical
  let K := Quotient (componentSetoid mate h)
  let π : T → K := Quotient.mk _
  have hπ : Function.Surjective π := Quotient.mk_surjective
  letI : Fintype K := Fintype.ofSurjective _ hπ
  let B := fun s : Dart T => mate s = s
  have same (s : Dart T) : π (mate s).1 = π s.1 := by
    by_cases hh : mate s = s
    · rw [hh]
    · apply Eq.symm
      apply Quotient.sound
      exact Relation.ReflTransGen.single (show PatchAdj mate s.1 (mate s).1 from ⟨s.2,hh,rfl⟩)
  have localBound (c : K) :
      Fintype.card {t : T // π t = c} ≤
        3 * Fintype.card {s : Dart T // B s ∧ π s.1 = c} := by
    let U := {t : T // π t = c}
    let forget : Dart U → Dart T := fun a => (a.1.val,a.2)
    have hf : Function.Injective forget := by
      intro x y he
      exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (congrArg (fun z : Dart T => z.2) he)
    let m : Dart U → Dart U := fun d =>
      (⟨(mate (forget d)).1, (same (forget d)).trans d.1.property⟩,(mate (forget d)).2)
    have hh : Function.Involutive m := by
      intro d
      apply hf
      exact h (forget d)
    have hfun (d : Dart U) : m d = d ↔ B (forget d) :=
      ⟨fun e => congrArg forget e, fun e => hf e⟩
    let lab : Dart U → O := label ∘ forget
    let sl : Dart U → Fin 2 → Fin 8 := slot ∘ forget
    have hsl : Function.Injective (fun c : Dart U × Fin 2 => (lab c.1,sl c.1 c.2)) := by
      intro x y e
      have ww : (forget x.1,x.2) = (forget y.1,y.2) := hslot e
      exact Prod.ext (hf (congrArg Prod.fst ww)) (congrArg (fun z : Dart T × Fin 2 => z.2) ww)
    have hmem (d : Dart U) : (rawEnds d).image lab = (rawEnds (forget d)).image label := by
      simp [rawEnds,lab,forget,nextCorner]
    obtain ⟨t,ht⟩ := hπ c
    obtain ⟨s,hsf,hst⟩ := hboundary t
    have hsc : π s.1 = c := (Quotient.sound hst).trans ht
    let root : Dart U := (⟨s.1,hsc⟩,s.2)
    have hrt (u : U) : Relation.ReflTransGen (PatchAdj m) root.1 u := by
      have hp : Relation.ReflTransGen (PatchAdj mate) s.1 u.val :=
        Quotient.exact (hsc.trans u.property.symm)
      have lift (v : T) (hv : Relation.ReflTransGen (PatchAdj mate) s.1 v) :
          ∀ hv' : π v = c, Relation.ReflTransGen (PatchAdj m) root.1 (⟨v,hv'⟩ : U) := by
        induction hv with
        | refl => intro _; exact .refl
        | @tail x y hx hs ih =>
          intro hy
          have hxc : π x = c := (Quotient.sound hx).symm.trans hsc
          obtain ⟨k,hne,hmate⟩ := hs
          refine (ih hxc).tail ⟨k,?_,Subtype.ext hmate⟩
          exact fun e => hne (congrArg forget e)
      exact lift u.val hp u.property
    have hmain := count_constructed_connected_patch lab m hh sl hsl
      (fun d => hD (forget d)) (fun d => by rw [hmem,hmem]; exact hs (forget d))
      (fun d hd he => hm (forget d) (fun e => hd (hf e)) (congrArg Subtype.val he))
      (fun d f hd hf' he => hf (hnodup _ _ ((hfun d).mp hd) ((hfun f).mp hf') (by rwa [hmem,hmem] at he)))
      root ((hfun root).mpr hsf) hrt
    let e : {d : Dart U // m d = d} ≃ {d : Dart T // B d ∧ π d.1 = c} :=
      { toFun := fun d => ⟨forget d.val,(hfun d.val).mp d.property,d.val.1.property⟩
        invFun := fun d => ⟨(⟨d.val.1,d.property.2⟩,d.val.2),(hfun _).mpr d.property.1⟩
        left_inv := by intro d; rfl
        right_inv := by intro d; rfl }
    rw [← Fintype.card_congr e]
    change Fintype.card U ≤ 3 * Fintype.card {d : Dart U // m d = d}
    rwa [Fintype.card_subtype (fun d : Dart U => m d = d)]
  have hsumLeft : (∑ c : K, Fintype.card {t : T // π t = c}) = Fintype.card T := by
    simpa [Fintype.card_subtype] using Finset.sum_fiberwise Finset.univ π (fun _ => (1 : ℕ))
  have hsumRight : (∑ c : K, Fintype.card {s : Dart T // B s ∧ π s.1 = c}) =
      (Finset.univ.filter B).card := by
    simpa [Fintype.card_subtype,Finset.filter_filter] using
      Finset.sum_fiberwise (Finset.univ.filter B) (fun s : Dart T => π s.1) (fun _ => (1 : ℕ))
  have htot := Finset.sum_le_sum (s := (Finset.univ : Finset K)) (fun c _ => localBound c)
  rw [← Finset.mul_sum,hsumRight,hsumLeft] at htot
  exact htot

#print axioms all_patch_triangles_le_three_boundary
end Components
end OSP.Thrackle
