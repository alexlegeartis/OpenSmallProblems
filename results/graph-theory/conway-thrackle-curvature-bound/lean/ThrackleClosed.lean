import ThracklePhysicalUnique
import ThrackleBiregular

namespace OSP.Thrackle
namespace Ribbon

variable {V E F T : Type*} [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq F] [DecidableEq T]
  {G : PlaneGraph V E} {R : Ribbon G F}

theorem two_edges_in_sector (s : R.Side) {a b : E} (hne : a ≠ b)
    (ha : a ∈ R.SecEdges s) (hb : b ∈ R.SecEdges s) :
    R.SecEdges s = {a,b} := by
  rw [R.sector_edges_side_pair] at *
  rcases Finset.mem_insert.mp ha with ha | ha <;> rcases Finset.mem_insert.mp hb with hb | hb
  · exact False.elim (hne (ha.trans hb.symm))
  · rw [ha,Finset.mem_singleton.mp hb]
  · rw [Finset.mem_singleton.mp ha,hb,Finset.pair_comm]
  · exact False.elim (hne ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm))

theorem same_simple_opposite_forces_two (s r₁ r₂ : R.Side)
    (hmin : 2 ≤ G.degree (R.vertex s.1 s.2))
    (hA : R.SecEdges s = {R.edgeAt r₁,R.edgeAt r₂})
    (hneq : R.edgeAt r₁ ≠ R.edgeAt r₂)
    (hSame : R.opposite r₁ = R.opposite r₂)
    (hdiff : R.opposite r₁ ≠ s.1)
    (hsimp : Function.Injective (R.vertex (R.opposite r₁))) :
    G.degree (R.vertex s.1 s.2) = 2 := by
  let v := R.vertex s.1 s.2
  have hin₁ : G.Incident v (R.edgeAt r₁) := secEdge_incident (by rw [hA]; simp)
  have hin₂ : G.Incident v (R.edgeAt r₂) := secEdge_incident (by rw [hA]; simp)
  obtain ⟨⟨f,i⟩,hfi,hvi,hei⟩ := R.corner_of_opposite_side r₁ v hin₁
  obtain ⟨⟨g,j⟩,hgj,hvj,hej⟩ := R.corner_of_opposite_side r₂ v hin₂
  have hfg : f = g := hfi.trans (hSame.trans hgj.symm)
  subst g
  change f = R.opposite r₁ at hfi
  have hIJ : i = j := by
    have hs : Function.Injective (R.vertex f) := by rwa [hfi]
    exact hs (hvi.trans hvj.symm)
  subst j
  have hST : s ≠ (⟨f,i⟩ : R.Side) := fun h =>
    hdiff (hfi.symm.trans (congrArg Sigma.fst h).symm)
  have hc := two_edges_in_sector ⟨f,i⟩ hneq hei hej
  exact R.eq_edges_two_corners_degree_two v s ⟨f,i⟩ rfl hvi hST hmin (hA.trans hc.symm)

namespace ChartSystem
variable (P : R.ChartSystem T)

def runMid (s : Dart T) : V := R.vertex (P.run s 1).1 (P.run s 1).2

theorem run_middle_degree_two (hmin : ∀ v, 2 ≤ G.degree v)
    (hOct : ∀ f, R.IsOctagon f → Function.Injective (R.vertex f)) (s : Dart T) :
    G.degree (P.runMid s) = 2 := by
  have hs : P.run s 1 = R.nextSide (P.run s 0) := ((P.2 s.1).run_next _).symm
  have hp : R.prevSide (P.run s 1) = P.run s 0 := by rw [hs,R.prev_nextSide]
  have hcard := R.corner_sector_edges_ne (P.run s 1) (hmin _)
  rw [hp] at hcard
  refine R.same_simple_opposite_forces_two (P.run s 1) (P.run s 0) (P.run s 1)
    (hmin _) ?_ hcard ?_ ?_ ?_
  · rw [R.sector_edges_side_pair,hp]
  · rw [P.opposite_run,P.opposite_run]
  · intro he
    have ht := congrArg R.len he
    rw [P.opposite_run_len] at ht
    change 8 = R.len (P.1 s.1) at ht
    rw [(P.2 s.1).length] at ht
    omega
  · apply hOct
    exact P.opposite_run_len _ _

theorem gap_middle_degree_two_of_mate (hmin : ∀ v, 2 ≤ G.degree v)
    (hV : ∀ t, Function.Injective (R.vertex (P.1 t)))
    (hE : ∀ t, Function.Injective (R.edge (P.1 t)))
    (s : Dart T) (hn : P.mate s ≠ s) :
    G.degree (P.gapMiddle s) = 2 := by
  let t := P.mate s
  have hc := P.mate_has_candidate s hn
  have hF := P.candidate_distinct_faces hE hc
  have hs (d : Dart T) : R.SecEdges (P.gap d 1) = P.gapKey d := by
    have he := congrArg R.prevSide (P.gap_next d)
    rw [R.prev_nextSide] at he
    rw [R.sector_edges_side_pair,←he]
    rfl
  have hsame : P.gapMiddle s = P.gapMiddle t := by
    rcases P.orientations_of_same_path hV hE s t hc.2.1 with ⟨_,_,hm,_⟩ | ⟨_,_,hm,_⟩ <;> exact hm
  exact R.eq_edges_two_corners_degree_two (P.gapMiddle s) (P.gap s 1) (P.gap t 1)
    rfl hsame.symm (fun h => hF (P.1.injective (congrArg Sigma.fst h).symm)) (hmin _)
    ((hs s).trans (hc.2.1.trans (hs t).symm))

theorem all_incident_if_sector_degree_two (s : R.Side)
    (h2 : G.degree (R.vertex s.1 s.2) = 2)
    {e : E} (he : G.Incident (R.vertex s.1 s.2) e) :
    e ∈ R.SecEdges s := by
  let v := R.vertex s.1 s.2
  have hs : R.SecEdges s ⊆ Finset.univ.filter (G.Incident v) :=
    fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _,secEdge_incident he⟩
  have hCard : (R.SecEdges s).card = 2 := by
    rw [R.sector_edges_side_pair]
    simp [R.corner_sector_edges_ne s (by omega)]
  have heq := Finset.eq_of_subset_of_card_le hs (by rw [hCard]; exact h2.le)
  rw [heq]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩

theorem all_incident_two_end_sectors (s t : Dart T) (i j : Fin 2)
    (hmin : ∀ v, 2 ≤ G.degree v)
    (hf : s.1 ≠ t.1) (hv : P.endVertex s i = P.endVertex t j)
    (he : R.edgeAt (P.gap s i) = R.edgeAt (P.gap t j))
    (hdeg : G.degree (P.endVertex s i) = 3)
    (e : E) (hin : G.Incident (P.endVertex s i) e) :
    e ∈ R.SecEdges (P.endSector s i) ∨ e ∈ R.SecEdges (P.endSector t j) := by
  let a := R.edgeAt (P.gap s i)
  let b := R.edgeAt (P.endRun s i)
  let c := R.edgeAt (P.endRun t j)
  have hab : a ≠ b := P.distinct_end_edges hmin s i
  have hac : a ≠ c := by dsimp [a,c]; rw [he]; exact P.distinct_end_edges hmin t j
  have hbc : b ≠ c := by
    intro hbc
    have hs : R.SecEdges (P.endSector s i) = R.SecEdges (P.endSector t j) := by
      rw [P.endEdge_set,P.endEdge_set,←he]
      exact congrArg (fun x => ({a,x} : Finset E)) hbc
    have hh := R.eq_edges_two_corners_degree_two (P.endVertex s i)
      (P.endSector s i) (P.endSector t j) rfl hv.symm
      (fun h => hf (P.1.injective ((P.endSector_face s i).symm.trans
        ((congrArg Sigma.fst h).trans (P.endSector_face t j))))) (hmin _) hs
    omega
  let endEdges : Finset E := ({a,b,c} : Finset E)
  have hsub : endEdges ⊆ Finset.univ.filter (G.Incident (P.endVertex s i)) := by
    intro x hx
    simp only [endEdges,Finset.mem_insert,Finset.mem_singleton] at hx
    apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rcases hx with rfl | rfl | rfl
    · exact secEdge_incident (by rw [P.endEdge_set]; simp [a])
    · exact P.end_incident s i
    · exact hv.symm ▸ P.end_incident t j
  have hcard : endEdges.card = 3 := by simp [endEdges,hab,hac,hbc]
  have hEq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact hdeg.le)
  have hhit : e ∈ endEdges := hEq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,hin⟩
  rw [P.endEdge_set,P.endEdge_set,←he]
  simp only [endEdges,Finset.mem_insert,Finset.mem_singleton] at hhit
  rcases hhit with hh | hh | hh
  · exact Or.inl (by simp [hh,a])
  · exact Or.inl (by simp [hh,b])
  · exact Or.inr (by simp [hh,c])


theorem chart_covers_sides (t : T) (k : ZMod (R.len (P.1 t))) :
    ∃ j : Fin 3, ∃ i : Fin 2, (⟨P.1 t,k⟩ : R.Side) = P.run (t,j) i ∨
      (⟨P.1 t,k⟩ : R.Side) = P.gap (t,j) i := by
  let x := (k-(P.2 t).start).val
  haveI : NeZero (R.len (P.1 t)) := ⟨by rw [(P.2 t).length]; decide⟩
  have hx : x < 12 := by simpa only [(P.2 t).length] using ZMod.val_lt (k-(P.2 t).start)
  have hEq : k = (P.2 t).start + (x : ZMod (R.len (P.1 t))) := by
    dsimp [x]
    rw [ZMod.natCast_zmod_val]
    ring
  have hmod := Nat.mod_lt x (by decide : 0 < 4)
  have hdiv : x/4 < 3 := by omega
  let j : Fin 3 := ⟨x/4,hdiv⟩
  by_cases hlt : x%4 < 2
  · let i : Fin 2 := ⟨x%4,hlt⟩
    refine ⟨j,i,Or.inl (congrArg (Sigma.mk (P.1 t)) ?_)⟩
    rw [hEq]
    exact congrArg (fun n : ℕ => (P.2 t).start + (n : ZMod (R.len (P.1 t)))) (by
      dsimp [j,i]; omega)
  · let i : Fin 2 := ⟨x%4-2,by omega⟩
    refine ⟨j,i,Or.inr (congrArg (Sigma.mk (P.1 t)) ?_)⟩
    rw [hEq]
    exact congrArg (fun n : ℕ => (P.2 t).start + (n : ZMod (R.len (P.1 t)))) (by
      dsimp [j,i]; omega)

def ClosedAt (t₀ : T) : Prop :=
  ∀ s : Dart T, Relation.ReflTransGen (PatchAdj P.mate) t₀ s.1 → P.mate s ≠ s

theorem mate_reachable {t₀ : T} {s : Dart T}
    (hR : Relation.ReflTransGen (PatchAdj P.mate) t₀ s.1) (hm : P.mate s ≠ s) :
    Relation.ReflTransGen (PatchAdj P.mate) t₀ (P.mate s).1 :=
  hR.tail ⟨s.2,hm,rfl⟩

theorem all_incident_at_closed_endpoint (hmin : ∀ v, 2 ≤ G.degree v)
    (hV : ∀ t, Function.Injective (R.vertex (P.1 t)))
    (hE : ∀ t, Function.Injective (R.edge (P.1 t)))
    {t₀ : T} (hc : P.ClosedAt t₀) (s : Dart T)
    (hR : Relation.ReflTransGen (PatchAdj P.mate) t₀ s.1)
    (i : Fin 2) (e : E) (he : G.Incident (P.endVertex s i) e) :
    ∃ q : R.Side, (∃ t, q.1 = P.1 t ∧ Relation.ReflTransGen (PatchAdj P.mate) t₀ t) ∧
      e ∈ R.SecEdges q := by
  let t := P.mate s
  have hn := hc s hR
  have hm := P.mate_has_candidate s hn
  have htr := P.mate_reachable hR hn
  have hf := (P.candidate_distinct_faces hE hm).symm
  have applyPair (i j : Fin 2) (hv : P.endVertex s i = P.endVertex t j)
      (heq : R.edgeAt (P.gap s i) = R.edgeAt (P.gap t j))
      (hd : G.degree (P.endVertex s i) = 3) (e : E) (he : G.Incident (P.endVertex s i) e) :
      ∃ q : R.Side, (∃ t, q.1 = P.1 t ∧ Relation.ReflTransGen (PatchAdj P.mate) t₀ t) ∧
        e ∈ R.SecEdges q := by
    rcases P.all_incident_two_end_sectors s t i j hmin hf hv heq hd e he with hh | hh
    · exact ⟨P.endSector s i,⟨s.1,P.endSector_face s i,hR⟩,hh⟩
    · exact ⟨P.endSector t j,⟨t.1,P.endSector_face t j,htr⟩,hh⟩
  rcases P.orientations_of_same_path hV hE s t hm.2.1 with
     ⟨⟨h0,h1⟩,hS,hM,hE⟩ | ⟨⟨h0,h1⟩,hS,hM,hE⟩
  · fin_cases i
    · exact applyPair 0 0 hS h0 hm.2.2.1 e he
    · exact applyPair 1 1 hE h1 hm.2.2.2.1 e he
  · fin_cases i
    · exact applyPair 0 1 hS h0 hm.2.2.1 e he
    · exact applyPair 1 0 hE h1 hm.2.2.2.1 e he

theorem closed_incident_captured (hmin : ∀ v, 2 ≤ G.degree v)
    (hOct : ∀ f, R.IsOctagon f → Function.Injective (R.vertex f))
    (hV : ∀ t, Function.Injective (R.vertex (P.1 t)))
    (hE : ∀ t, Function.Injective (R.edge (P.1 t)))
    {t₀ : T} (hc : P.ClosedAt t₀) (t : T)
    (hR : Relation.ReflTransGen (PatchAdj P.mate) t₀ t)
    (k : ZMod (R.len (P.1 t))) (e : E) (he : G.Incident (R.vertex (P.1 t) k) e) :
    ∃ u : T, Relation.ReflTransGen (PatchAdj P.mate) t₀ u ∧
      ∃ l : ZMod (R.len (P.1 u)), R.edge (P.1 u) l = e := by
  have done (q : R.Side) (h : ∃ t, q.1 = P.1 t ∧ Relation.ReflTransGen (PatchAdj P.mate) t₀ t)
      (he : e ∈ R.SecEdges q) : ∃ u : T, Relation.ReflTransGen (PatchAdj P.mate) t₀ u ∧
        ∃ l : ZMod (R.len (P.1 u)), R.edge (P.1 u) l = e := by
    obtain ⟨u,hu,hr⟩ := h
    rcases q with ⟨f,k⟩
    change f = P.1 u at hu
    subst f
    refine ⟨u,hr,?_⟩
    rw [R.sector_edges_side_pair] at he
    rcases Finset.mem_insert.mp he with hh | hh
    · exact ⟨k-1,hh.symm⟩
    · exact ⟨k,(Finset.mem_singleton.mp hh).symm⟩
  obtain ⟨j,i,hi⟩ := P.chart_covers_sides t k
  let s : Dart T := (t,j)
  rcases hi with hi | hi
  · fin_cases i
    · have hq : P.endSector ((t,j+2)) 1 = P.run s 0 := by
        change R.nextSide (P.gap ((t,j+2)) 1) = _
        rw [P.next_gap_run]
        have he : nextCorner ((t,j+2)) = s := by fin_cases j <;> rfl
        rw [he]
      have hv : G.Incident (P.endVertex ((t,j+2)) 1) e := by
        unfold endVertex
        rw [hq]
        exact (congrArg (fun d : R.Side => G.Incident (R.vertex d.1 d.2) e) hi).mp he
      obtain ⟨q,hq,he⟩ := P.all_incident_at_closed_endpoint hmin hV hE hc
        ((t,j+2)) hR 1 e hv
      exact done q hq he
    · have hv : G.Incident (P.runMid s) e := by
        unfold runMid
        exact (congrArg (fun d : R.Side => G.Incident (R.vertex d.1 d.2) e) hi).mp he
      have hd := P.run_middle_degree_two hmin hOct s
      exact done (P.run s 1) ⟨t,rfl,hR⟩ (all_incident_if_sector_degree_two (R := R) _ hd hv)
  · fin_cases i
    · have hv : G.Incident (P.endVertex s 0) e := by
        unfold endVertex
        change G.Incident (R.vertex (P.gap s 0).1 (P.gap s 0).2) e
        exact (congrArg (fun d : R.Side => G.Incident (R.vertex d.1 d.2) e) hi).mp he
      obtain ⟨q,hq,he⟩ := P.all_incident_at_closed_endpoint hmin hV hE hc s hR 0 e hv
      exact done q hq he
    · have hv : G.Incident (P.gapMiddle s) e := by
        unfold gapMiddle
        exact (congrArg (fun d : R.Side => G.Incident (R.vertex d.1 d.2) e) hi).mp he
      have hd := P.gap_middle_degree_two_of_mate hmin hV hE s (hc s hR)
      exact done (P.gap s 1) ⟨t,rfl,hR⟩ (all_incident_if_sector_degree_two (R := R) _ hd hv)


theorem closed_side_biregular (hmin : ∀ v, 2 ≤ G.degree v)
    (hOct : ∀ f, R.IsOctagon f → Function.Injective (R.vertex f))
    (hV : ∀ t, Function.Injective (R.vertex (P.1 t)))
    (hE : ∀ t, Function.Injective (R.edge (P.1 t)))
    {t₀ : T} (hc : P.ClosedAt t₀) (t : T)
    (hR : Relation.ReflTransGen (PatchAdj P.mate) t₀ t)
    (k : ZMod (R.len (P.1 t))) :
    let e := R.edge (P.1 t) k
    (G.degree (G.left e) = 2 ∧ G.degree (G.right e) = 3) ∨
    (G.degree (G.left e) = 3 ∧ G.degree (G.right e) = 2) := by
  obtain ⟨j,i,hi⟩ := P.chart_covers_sides t k
  let s : Dart T := (t,j)
  let r : Dart T := (t,j+2)
  have hrt : nextCorner r = s := by fin_cases j <;> rfl
  have hR2 : Relation.ReflTransGen (PatchAdj P.mate) t₀ r.1 := hR
  have hCand := P.mate_has_candidate s (hc s hR)
  have hCandPrev := P.mate_has_candidate r (hc r hR2)
  have hStart : G.degree (P.gapStart s) = 3 := hCand.2.2.1
  have hEnd : G.degree (P.gapEnd s) = 3 := hCand.2.2.2.1
  have hrS : G.degree (R.vertex (P.run s 0).1 (P.run s 0).2) = 3 := by
    have he := P.next_gap_run r
    rw [hrt] at he
    exact (congrArg (fun d : R.Side => G.degree (R.vertex d.1 d.2) = 3) he).mp hCandPrev.2.2.2.1
  have hrM := P.run_middle_degree_two hmin hOct s
  have hgM := P.gap_middle_degree_two_of_mate hmin hV hE s (hc s hR)
  have hends (q : R.Side)
      (h : (G.degree (R.vertex q.1 q.2) = 2 ∧
        G.degree (R.vertex (R.nextSide q).1 (R.nextSide q).2) = 3) ∨
        (G.degree (R.vertex q.1 q.2) = 3 ∧
        G.degree (R.vertex (R.nextSide q).1 (R.nextSide q).2) = 2)) :
      (G.degree (G.left (R.edgeAt q)) = 2 ∧ G.degree (G.right (R.edgeAt q)) = 3) ∨
      (G.degree (G.left (R.edgeAt q)) = 3 ∧ G.degree (G.right (R.edgeAt q)) = 2) := by
    rcases R.joins q.1 q.2 with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · unfold Ribbon.edgeAt
      rw [h1,h2]
      exact h
    · unfold Ribbon.edgeAt
      rw [h1,h2]
      change (G.degree (R.vertex q.1 q.2) = 2 ∧
        G.degree (R.vertex q.1 (q.2+1)) = 3) ∨
        (G.degree (R.vertex q.1 q.2) = 3 ∧
        G.degree (R.vertex q.1 (q.2+1)) = 2) at h
      tauto
  let goal := fun (q : R.Side) =>
      (G.degree (G.left (R.edgeAt q)) = 2 ∧ G.degree (G.right (R.edgeAt q)) = 3) ∨
      (G.degree (G.left (R.edgeAt q)) = 3 ∧ G.degree (G.right (R.edgeAt q)) = 2)
  change goal (⟨P.1 t,k⟩ : R.Side)
  rcases hi with hi | hi
  · rw [hi]
    fin_cases i
    · apply hends (P.run s 0)
      have hx : R.nextSide (P.run s 0) = P.run s 1 := (P.2 t).run_next j
      exact Or.inr ⟨hrS, (congrArg (fun d : R.Side => G.degree (R.vertex d.1 d.2) = 2) hx).mpr hrM⟩
    · apply hends (P.run s 1)
      have hx : R.nextSide (P.run s 1) = P.gap s 0 := by
        rw [←P.prev_gap_run s,R.next_prevSide]
      exact Or.inl ⟨hrM,(congrArg (fun d : R.Side => G.degree (R.vertex d.1 d.2) = 3) hx).mpr hStart⟩
  · rw [hi]
    fin_cases i
    · apply hends (P.gap s 0)
      exact Or.inr ⟨hStart,(congrArg (fun d : R.Side => G.degree (R.vertex d.1 d.2) = 2)
        (P.gap_next s)).mpr hgM⟩
    · exact hends (P.gap s 1) (Or.inl ⟨hgM,hEnd⟩)

theorem closed_component_ratio [Fintype V] (hG : G.Connected)
    (hmin : ∀ v, 2 ≤ G.degree v)
    (hOct : ∀ f, R.IsOctagon f → Function.Injective (R.vertex f))
    (hV : ∀ t, Function.Injective (R.vertex (P.1 t)))
    (hE : ∀ t, Function.Injective (R.edge (P.1 t)))
    (t₀ : T) (hc : P.ClosedAt t₀) :
    5 * Fintype.card E = 6 * Fintype.card V := by
  let selected (v : V) := ∃ t, Relation.ReflTransGen (PatchAdj P.mate) t₀ t ∧
    ∃ k, R.vertex (P.1 t) k = v
  let v₀ := R.vertex (P.1 t₀) 0
  have hS : selected v₀ := ⟨t₀,.refl,0,rfl⟩
  have forward (x y : V) (hx : selected x) (hxy : G.Adjacent x y) : selected y := by
    obtain ⟨t,ht,k,hk⟩ := hx
    obtain ⟨e,h|h⟩ := hxy
    all_goals
      have hxE : G.Incident (R.vertex (P.1 t) k) e := by
        rw [hk]
        first | exact Or.inl h.1 | exact Or.inr h.1
      obtain ⟨u,hu,l,hl⟩ := P.closed_incident_captured hmin hOct hV hE hc t ht k e hxE
      have hyE : G.Incident y (R.edgeAt ⟨P.1 u,l⟩) := by
        change G.Incident y (R.edge (P.1 u) l)
        rw [hl]
        first | exact Or.inl h.2 | exact Or.inr h.2
      rcases (R.end_vertices_in_edge (⟨P.1 u,l⟩ : R.Side) y).mp hyE with hz | hz
      · exact ⟨u,hu,l,hz⟩
      · exact ⟨u,hu,l+1,hz⟩
  have reach (x y : V) (hxy : Relation.ReflTransGen G.Adjacent x y) :
      selected x → selected y := by
    induction hxy with
    | refl => exact id
    | tail _ hh ih => exact fun hx => forward _ _ (ih hx) hh
  obtain ⟨vstar,hv⟩ := hG
  have hsym (x y : V) (h : Relation.ReflTransGen G.Adjacent x y) :
      Relation.ReflTransGen G.Adjacent y x := by
    induction h with
    | refl => exact .refl
    | tail _ hxy ih => exact (Relation.ReflTransGen.single (G.adjacent_symm hxy)).trans ih
  have hb : Relation.ReflTransGen G.Adjacent v₀ vstar := hsym _ _ (hv v₀)
  have hAll (v : V) : selected v := reach vstar v (hv v) (reach v₀ vstar hb hS)
  have hEAll (e : E) : (G.degree (G.left e) = 2 ∧ G.degree (G.right e) = 3) ∨
      (G.degree (G.left e) = 3 ∧ G.degree (G.right e) = 2) := by
    obtain ⟨t,ht,k,hk⟩ := hAll (G.left e)
    obtain ⟨u,hu,l,hl⟩ := P.closed_incident_captured hmin hOct hV hE hc t ht k e
      (Or.inl hk.symm)
    rw [←hl]
    exact P.closed_side_biregular hmin hOct hV hE hc u hu l
  have hvAll (v : V) : G.degree v = 2 ∨ G.degree v = 3 := by
    have hnon : (Finset.univ.filter (G.Incident v)).Nonempty :=
      Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (hmin v))
    obtain ⟨e,he⟩ := hnon
    have he := (Finset.mem_filter.mp he).2
    rcases he with hh | hh
    · rcases hEAll e with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · exact Or.inl (hh ▸ h1)
      · exact Or.inr (hh ▸ h1)
    · rcases hEAll e with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · exact Or.inr (hh ▸ h2)
      · exact Or.inl (hh ▸ h2)
  exact G.closed_biregular_ratio hvAll hEAll

#print axioms closed_component_ratio
#print axioms closed_incident_captured
#print axioms all_incident_two_end_sectors
#print axioms run_middle_degree_two
#print axioms gap_middle_degree_two_of_mate
end ChartSystem
end Ribbon
end OSP.Thrackle
