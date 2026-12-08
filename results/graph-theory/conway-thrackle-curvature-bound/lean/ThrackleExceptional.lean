import ThrackleBoundaryLocal

namespace OSP.Thrackle
namespace Ribbon
variable {V E F T : Type*} [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq F] [DecidableEq T]
  {G : PlaneGraph V E} {R : Ribbon G F}

theorem edge_occurrence_of_sector (s : R.Side) {e : E} (he : e ∈ R.SecEdges s) :
    ∃ q : R.Side, q.1 = s.1 ∧ R.edgeAt q = e := by
  rw [R.sector_edges_side_pair] at he
  rcases Finset.mem_insert.mp he with he | he
  · exact ⟨R.prevSide s,rfl,he.symm⟩
  · exact ⟨s,rfl,(Finset.mem_singleton.mp he).symm⟩

theorem sector_second_edge (s : R.Side) (hv : 2 ≤ G.degree (R.vertex s.1 s.2))
    {g : E} (hg : g ∈ R.SecEdges s) :
    ∃ b, g ≠ b ∧ R.SecEdges s = {g,b} := by
  rw [R.sector_edges_side_pair] at hg ⊢
  have hne := R.corner_sector_edges_ne s hv
  rcases Finset.mem_insert.mp hg with rfl | hh
  · exact ⟨_,hne,rfl⟩
  · rcases Finset.mem_singleton.mp hh with rfl
    exact ⟨_,hne.symm,Finset.pair_comm _ _⟩

theorem opposite_faces_share_edge_of_third_sector (v : V) (s t r : R.Side)
    (hs : R.vertex s.1 s.2 = v) (ht : R.vertex t.1 t.2 = v)
    (h3 : G.degree v = 3) (hst : s.1 ≠ t.1)
    (g a b : E) (hga : g ≠ a) (hgb : g ≠ b)
    (hA : R.SecEdges s = {g,a}) (hB : R.SecEdges t = {g,b})
    (hr : R.edgeAt r = a) (hoc : R.opposite r ≠ s.1) (hod : R.opposite r ≠ t.1) :
    ∃ side : R.Side, side.1 = t.1 ∧ R.opposite side = R.opposite r := by
  have hn : s ≠ t := fun e => hst (congrArg Sigma.fst e)
  have hab : a ≠ b := by
    intro e
    have h2 := R.eq_edges_two_corners_degree_two v s t hs ht hn (by omega) (by simpa [e,hB] using hA)
    omega
  obtain ⟨u,hu,hU⟩ := R.third_ribbon_corner_at_degree_three v s t hs ht h3 hn g a b hga hgb hA hB
  have hInc : G.Incident v (R.edgeAt r) := by
    rw [hr,←hs]
    exact secEdge_incident (by rw [hA]; simp)
  obtain ⟨w,hw,hv,he⟩ := R.corner_of_opposite_side r v hInc
  have hsu : s ≠ u := by
    intro h
    have hx : g ∈ R.SecEdges u := by rw [← h,hA]; simp
    simp [hU,hga,hgb] at hx
  have hw' := R.at_most_two_corners_along_edge v a s u w hs hu hv
    (by simp [hA]) (by simp [hU]) (by rwa [hr] at he) hsu
  have hwu : w = u := hw'.resolve_left (fun h => hoc (hw.symm.trans (congrArg Sigma.fst h)))
  have hface : u.1 = R.opposite r := by rwa [← hwu]
  obtain ⟨x,hx,heX⟩ := R.edge_occurrence_of_sector t (e := b) (by rw [hB]; simp)
  obtain ⟨y,hy,heY⟩ := R.edge_occurrence_of_sector u (e := b) (by rw [hU]; simp)
  have hEdges : R.edgeAt y = R.edgeAt x := heY.trans heX.symm
  have hneq : y ≠ x := by
    intro h
    exact hod (hface.symm.trans (hy.symm.trans ((congrArg Sigma.fst h).trans hx)))
  have hOpp := ((R.other_edge_fiber y x).mp hEdges).resolve_left hneq
  exact ⟨x,hx,(congrArg Sigma.fst hOpp).symm.trans (hy.trans hface)⟩

namespace ChartSystem
variable (P : R.ChartSystem T)

def Exceptional (s : Dart T) : Prop :=
  G.degree (P.gapMiddle s) = 2 ∧ R.IsDecagon (P.gapOpposite s)

theorem exceptional_ends_high
    (hmin : ∀ v, 2 ≤ G.degree v)
    (hE : ∀ t, Function.Injective (R.edge (P.1 t)))
    (hNoOctDec : ∀ q : R.Side, R.IsDecagon q.1 → ¬R.IsOctagon (R.opposite q))
    (s : Dart T) (hExc : P.Exceptional s) (i : Fin 2) :
    4 ≤ G.degree (P.endVertex s i) := by
  let v := P.endVertex s i
  let c := P.endSector s i
  let e := R.edgeAt (P.gap s i)
  let r := P.endRun s i
  have hx : G.Incident v e := secEdge_incident (by rw [P.endEdge_set]; simp [e])
  obtain ⟨d,hd,hv,he⟩ := R.corner_of_opposite_side (P.gap s i) v hx
  have hDec : R.IsDecagon d.1 := by
    rw [hd]
    exact (congrArg R.IsDecagon (P.other_gap_labels hE s hExc.1 i)).mpr hExc.2
  have hOct : R.IsOctagon (R.opposite r) := by
    rw [P.endRun_opposite]
    exact P.end_on_label_oct s i
  have hdDifferent : d.1 ≠ c.1 := by
    intro e
    have eq := congrArg R.len e
    rw [P.endSector_face,(P.2 s.1).length] at eq
    have hh : R.len d.1 = 10 := hDec
    omega
  have hRunDistinct : R.opposite r ≠ c.1 := by
    rw [P.endRun_opposite,P.endSector_face]
    exact P.endLabel_ne_face _ _
  obtain ⟨b,hb,hSec⟩ := R.sector_second_edge d (by rw [hv]; exact hmin _) he
  have h2 : G.degree v ≠ 2 := by
    intro hh
    have hsec := R.degree_two_sectors_have_same_rays c d v hh rfl hv
    have hrun : R.edgeAt r ∈ R.SecEdges d := by rw [←hsec,P.endEdge_set]; simp [r]
    have ht : R.opposite r = d.1 := by
      have hr := P.end_incident s i
      obtain ⟨u,hu,hvu,huE⟩ := R.corner_of_opposite_side r v hr
      have hnc : c ≠ d := fun h => hdDifferent (congrArg Sigma.fst h).symm
      have hnu : c ≠ u := fun h => hRunDistinct (hu.symm.trans (congrArg Sigma.fst h).symm)
      exact hu.symm.trans (congrArg Sigma.fst (R.unique_second_sector_at_two v c d u rfl hv hvu hh hnc hnu)).symm
    have hEq := congrArg R.len ht
    have hLen : R.len d.1 = 10 := hDec
    have hL8 : R.len (R.opposite r) = 8 := hOct
    omega
  have h3 : G.degree v ≠ 3 := by
    intro hh
    have hDist : R.opposite r ≠ d.1 := by
      intro eq
      have heq := congrArg R.len eq
      have hLen : R.len d.1 = 10 := hDec
      have hL8 : R.len (R.opposite r) = 8 := hOct
      omega
    obtain ⟨x,hx,heX⟩ := R.opposite_faces_share_edge_of_third_sector v c d r rfl hv hh
      (Ne.symm hdDifferent) e (R.edgeAt r) b (P.distinct_end_edges hmin s i) hb
      (P.endEdge_set s i) hSec rfl hRunDistinct hDist
    exact hNoOctDec x (hx.symm ▸ hDec) (heX.symm ▸ hOct)
  have hm := hmin v
  change 4 ≤ G.degree v
  omega

#print axioms exceptional_ends_high
end ChartSystem
end Ribbon
end OSP.Thrackle

namespace OSP.Thrackle
namespace Ribbon
namespace ChartSystem

variable {V E F T : Type*} [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq F] [DecidableEq T]
  {G : PlaneGraph V E} {R : Ribbon G F} (P : R.ChartSystem T)

theorem endSector_injective :
    Function.Injective (fun a : Dart T × Fin 2 => P.endSector a.1 a.2) := by
  rintro ⟨⟨t,k⟩,i⟩ ⟨⟨u,l⟩,j⟩ he
  have htu : t = u := P.1.injective ((P.endSector_face _ _).symm.trans
    ((congrArg Sigma.fst he).trans (P.endSector_face _ _)))
  subst u
  fin_cases i <;> fin_cases j
  · have e' : P.gap (t,k) 0 = P.gap (t,l) 0 := he
    exact P.gapSystem_injective (a₁ := ((t,k),0)) (a₂ := ((t,l),0)) e'
  · exfalso
    have hE : P.gap (t,k) 0 = P.run (nextCorner (t,l)) 0 := he.trans (P.next_gap_run (t,l))
    have hr := eq_of_heq (Sigma.mk.inj_iff.mp hE).2
    change (P.2 t).start + ((4*k.val+2+0 : ℕ) : ZMod (R.len (P.1 t))) =
      (P.2 t).start + ((4*(l+1).val+0 : ℕ) : ZMod (R.len (P.1 t))) at hr
    have hh := congrArg ZMod.val (add_left_cancel hr)
    have h1 : 4*k.val+2+0 < R.len (P.1 t) := by rw [(P.2 t).length]; have := k.isLt; omega
    have h2 : 4*(l+1).val+0 < R.len (P.1 t) := by rw [(P.2 t).length]; have := (l+1).isLt; omega
    rw [ZMod.val_natCast_of_lt h1,ZMod.val_natCast_of_lt h2] at hh
    omega
  · exfalso
    have hE : P.gap (t,l) 0 = P.run (nextCorner (t,k)) 0 := he.symm.trans (P.next_gap_run (t,k))
    have hr := eq_of_heq (Sigma.mk.inj_iff.mp hE).2
    change (P.2 t).start + ((4*l.val+2+0 : ℕ) : ZMod (R.len (P.1 t))) =
      (P.2 t).start + ((4*(k+1).val+0 : ℕ) : ZMod (R.len (P.1 t))) at hr
    have hh := congrArg ZMod.val (add_left_cancel hr)
    have h1 : 4*l.val+2+0 < R.len (P.1 t) := by rw [(P.2 t).length]; have := l.isLt; omega
    have h2 : 4*(k+1).val+0 < R.len (P.1 t) := by rw [(P.2 t).length]; have := (k+1).isLt; omega
    rw [ZMod.val_natCast_of_lt h1,ZMod.val_natCast_of_lt h2] at hh
    omega
  · have h1 : P.endSector (t,k) 1 = P.run (nextCorner (t,k)) 0 := P.next_gap_run _
    have h2 : P.endSector (t,l) 1 = P.run (nextCorner (t,l)) 0 := P.next_gap_run _
    have hh := P.runSystem_injective (a₁ := (nextCorner (t,k),0)) (a₂ := (nextCorner (t,l),0))
      (h1.symm.trans (he.trans h2))
    have hk := congrArg (fun q : Dart T × Fin 2 => q.1.2) hh
    change k+1 = l+1 at hk
    have hkl := add_right_cancel hk
    subst l
    rfl

theorem sector_labels_identified_at_same_vertex
    (hOct : ∀ f, R.IsOctagon f → Function.Injective (R.vertex f))
    (hsep : R.OctagonsSeparated) (s t : Dart T) (i j : Fin 2)
    (hv : P.endVertex s i = P.endVertex t j) :
    P.endLabel s i = P.endLabel t j := by
  by_contra hne
  exact (hsep _ _ (P.end_on_label_oct s i) (P.end_on_label_oct t j) hne _ _
    (P.end_on_label s i) (P.end_on_label t j)).1 hv

theorem neighbor_sector_index {n : ℕ} (a b g : ZMod n)
    (hne : a ≠ b) (ha : g = a ∨ g = a+1) (hb : g = b ∨ g = b+1) :
    a = b+1 ∨ a = b-1 := by
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact False.elim (hne (ha.symm.trans hb))
  · exact Or.inl (ha.symm.trans hb)
  · exact Or.inr (by rw [← hb,ha]; exact (add_sub_cancel_right a 1).symm)
  · exact False.elim (hne (add_right_cancel (ha.symm.trans hb)))

theorem any_vertex_at_most_two_regular_gap_ends [Fintype T]
    (hOct : ∀ f, R.IsOctagon f → Function.Injective (R.vertex f))
    (hsep : R.OctagonsSeparated) (v : V) :
    ((Finset.univ : Finset (Dart T × Fin 2)).filter
      (fun d => P.endVertex d.1 d.2 = v)).card ≤ 2 := by
  classical
  let S := (Finset.univ : Finset (Dart T × Fin 2)).filter (fun d => P.endVertex d.1 d.2 = v)
  by_cases h0 : S.Nonempty
  · obtain ⟨⟨s,i⟩,h0'⟩ := h0
    have hs : P.endVertex s i = v := (Finset.mem_filter.mp h0').2
    let f := P.endLabel s i
    obtain ⟨k,hk⟩ := P.end_contains_label_vertex s i
    let O : R.Side := ⟨f,k⟩
    have hO : R.vertex O.1 O.2 = v := hk.trans hs
    obtain ⟨b,hb⟩ := R.sectorIndex_exists O v hO
    have hx (d : Dart T × Fin 2) (hd : d ∈ S) :
        ∃ a : ZMod (G.degree v), R.sectorAt v a = P.endSector d.1 d.2 ∧
          (a = b+1 ∨ a = b-1) := by
      have hV : P.endVertex d.1 d.2 = v := (Finset.mem_filter.mp hd).2
      obtain ⟨a,ha⟩ := R.sectorIndex_exists (P.endSector d.1 d.2) v hV
      have hLbl : P.endLabel d.1 d.2 = f :=
        P.sector_labels_identified_at_same_vertex hOct hsep d.1 s d.2 i (hV.trans hs.symm)
      have hne : a ≠ b := by
        intro he
        have hface : (P.endSector d.1 d.2).1 = f := by
          have hSS := ha.symm.trans ((congrArg (R.sectorAt v) he).trans hb)
          exact congrArg Sigma.fst hSS
        exact P.endLabel_ne_face d.1 d.2 (hLbl.trans (hface.symm.trans (P.endSector_face _ _)))
      let r := P.endRun d.1 d.2
      obtain ⟨c,hc,hv,he⟩ := R.corner_of_opposite_side r v (hV ▸ P.end_incident d.1 d.2)
      have hcf : c.1 = f := hc.trans ((P.endRun_opposite _ _).trans hLbl)
      have hce : c = O := by
        rcases c with ⟨f',k'⟩
        change f' = f at hcf
        subst f'
        have hf : Function.Injective (R.vertex f) := hOct f (P.end_on_label_oct s i)
        exact congrArg (Sigma.mk f) (hf (hv.trans hO.symm))
      have he1 : R.edgeAt r ∈ R.SecEdges (R.sectorAt v a) := by rw [ha,P.endEdge_set]; simp [r]
      have he2 : R.edgeAt r ∈ R.SecEdges (R.sectorAt v b) := by rwa [hb,←hce]
      rw [R.sectorAt_edges] at he1 he2
      have hg : ∃ g, R.edgeAt r = R.rayVal v g := by
        rcases Finset.mem_insert.mp he1 with h1 | h1
        · exact ⟨a,h1⟩
        · exact ⟨a+1,Finset.mem_singleton.mp h1⟩
      obtain ⟨g,hg⟩ := hg
      have hpos (x : ZMod (G.degree v)) (hx : R.edgeAt r ∈ ({R.rayVal v x,R.rayVal v (x+1)} : Finset E)) :
          g = x ∨ g = x+1 := by
        rw [hg] at hx
        rcases Finset.mem_insert.mp hx with hh | hh
        · exact Or.inl ((R.rayVal v).injective hh)
        · exact Or.inr ((R.rayVal v).injective (Finset.mem_singleton.mp hh))
      exact ⟨a,ha,neighbor_sector_index a b g hne (hpos _ he1) (hpos _ he2)⟩
    let dest : Finset (ZMod (G.degree v)) := {b+1,b-1}
    let selector : Dart T × Fin 2 → ZMod (G.degree v) := fun d =>
      if hd : d ∈ S then Classical.choose (hx d hd) else b
    have hSel (d : Dart T × Fin 2) (hd : d ∈ S) :
        selector d = Classical.choose (hx d hd) := dif_pos hd
    have hcard : S.card ≤ dest.card := by
      apply Finset.card_le_card_of_injOn selector
      · intro d hd
        have hd' : d ∈ S := hd
        change selector d ∈ dest
        rw [hSel d hd']
        simpa only [dest,Finset.mem_insert,Finset.mem_singleton] using
          (Classical.choose_spec (hx d hd')).2
      · intro x hx' y hy' he
        have hx'' : x ∈ S := hx'
        have hy'' : y ∈ S := hy'
        rw [hSel x hx'',hSel y hy''] at he
        have h1 := (Classical.choose_spec (hx x hx'')).1
        have h2 := (Classical.choose_spec (hx y hy'')).1
        exact P.endSector_injective (h1.symm.trans ((congrArg (R.sectorAt v) he).trans h2))
    change S.card ≤ 2
    apply hcard.trans
    by_cases he : b+1 = b-1 <;> simp [dest,he]
  · change S.card ≤ 2
    rw [Finset.not_nonempty_iff_eq_empty.mp h0]
    simp

#print axioms any_vertex_at_most_two_regular_gap_ends
end ChartSystem
end Ribbon
end OSP.Thrackle
