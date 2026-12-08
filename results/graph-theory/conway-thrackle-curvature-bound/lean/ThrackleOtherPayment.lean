import ThrackleVertexPayment
import ThrackleTransitions

namespace OSP.Thrackle
namespace Ribbon
open scoped BigOperators Classical
variable {V E F T : Type*} [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq F] [DecidableEq T]
  {G : PlaneGraph V E} {R : Ribbon G F}

def faceIndex (f : F) (s : R.Side) (h : s.1 = f) : ZMod (R.len f) := h ▸ s.2

theorem faceIndex_mk (f : F) (s : R.Side) (h : s.1 = f) :
    (⟨f,faceIndex f s h⟩ : R.Side) = s := by
  rcases s with ⟨s,k⟩
  change s = f at h
  subst s
  rfl

namespace ChartSystem
variable (P : R.ChartSystem T) [Fintype T]

noncomputable def mode4At (f : F) : Finset (Dart T) :=
  Finset.univ.filter (fun s => P.Mode4 s ∧ P.gapOpposite s = f)

theorem mode4_face_is_long {f : F} {s : Dart T} (hs : s ∈ P.mode4At f) :
    12 ≤ R.len f := by
  have h := (Finset.mem_filter.mp hs).2
  exact h.2 ▸ h.1.2.2.1

theorem mode4_nonregular
    (hV : ∀ t, Function.Injective (R.vertex (P.1 t)))
    (hE : ∀ t, Function.Injective (R.edge (P.1 t)))
    {f : F} {s : Dart T} (hs : s ∈ P.mode4At f) :
    ∀ t, P.1 t ≠ f := by
  have h := (Finset.mem_filter.mp hs).2
  intro t he
  exact P.ordinary_degree_three_boundary_receiver_nonregular hV hE s
    h.1.2.1 h.1.2.2.2.1 h.1.2.2.2.2 h.1.1 t (h.2.trans he.symm)

theorem receiver_side_faces (hE : ∀ t, Function.Injective (R.edge (P.1 t)))
    (s : Dart T) (hd : G.degree (P.gapMiddle s) = 2) (c : R.Side)
    (hc : c = P.receiver s ∨ c = R.prevSide (P.receiver s)) :
    R.opposite c = P.1 s.1 := by
  have hM : R.edgeAt c ∈ R.SecEdges (P.receiver s) := corner_of_occurrence_at hc
  rw [P.receiver_edges s hd] at hM
  obtain ⟨i,hi⟩ : ∃ i : Fin 2, R.edgeAt c = R.edgeAt (P.gap s i) := by
    rcases Finset.mem_insert.mp hM with hh | hh
    · exact ⟨0,hh⟩
    · exact ⟨1,Finset.mem_singleton.mp hh⟩
  have hface : c.1 = P.gapOpposite s := by
    rcases hc with rfl | rfl <;> exact P.receiver_face s
  have hc' : c ≠ P.gap s i := fun e =>
    P.gap_opposite_sector_ne_source hE s (hface.symm.trans (congrArg Sigma.fst e))
  have he := ((R.other_edge_fiber c (P.gap s i)).mp hi).resolve_left hc'
  rw [he]
  exact congrArg Sigma.fst (R.other_involution _)

theorem mode4_side_count (hE : ∀ t, Function.Injective (R.edge (P.1 t))) (f : F) :
    2*(P.mode4At f).card + R.hexSides f + R.octSides f ≤ R.len f := by
  classical
  let Z := ZMod (R.len f)
  letI : NeZero (R.len f) := ⟨(R.positive f).ne'⟩
  let X := (Finset.univ : Finset Z).filter (fun k =>
    R.len (R.opposite ⟨f,k⟩) ≠ 6 ∧ R.len (R.opposite ⟨f,k⟩) ≠ 8)
  let φ (u : (P.mode4At f) × Fin 2) :=
    faceIndex f (R.other (P.gap u.1.val u.2)) (by
      have h := (Finset.mem_filter.mp u.1.property).2
      exact (P.other_gap_labels hE _ h.1.2.1 _).trans h.2)
  have hφ : Function.Injective φ := by
    intro a b he
    have hh := congrArg (fun k : ZMod (R.len f) => (⟨f,k⟩ : R.Side)) he
    simp only [φ,faceIndex_mk] at hh
    have heq := P.receiver_side_injective (a₁ := (a.1.val,a.2)) (a₂ := (b.1.val,b.2)) hh
    exact Prod.ext (Subtype.ext (congrArg Prod.fst heq)) (congrArg (fun q : Dart T × Fin 2 => q.2) heq)
  have hX (a : (P.mode4At f) × Fin 2) : φ a ∈ X := by
    apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    change (R.len (R.opposite ⟨f,φ a⟩) ≠ 6 ∧ R.len (R.opposite ⟨f,φ a⟩) ≠ 8)
    have hop : R.opposite ⟨f,φ a⟩ = P.1 a.1.val.1 := by
      unfold φ
      rw [faceIndex_mk]
      exact congrArg Sigma.fst (R.other_involution _)
    rw [hop,(P.2 a.1.val.1).length]
    decide
  let embed : (P.mode4At f) × Fin 2 ↪ X := ⟨fun a => ⟨φ a,hX a⟩,fun _ _ h => hφ (congrArg Subtype.val h)⟩
  have hcard := Fintype.card_le_of_injective embed embed.injective
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Fintype.card_coe] at hcard
  let Y := (Finset.univ : Finset Z).filter (fun k => R.len (R.opposite ⟨f,k⟩) = 6)
  let W := (Finset.univ : Finset Z).filter (fun k => R.len (R.opposite ⟨f,k⟩) = 8)
  have hY : Y.card = R.hexSides f := rfl
  have hW : W.card = R.octSides f := rfl
  have hd : Disjoint X (Y ∪ W) := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    have h1 := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_union.mp h2 with h2 | h2
    · exact h1.1 (Finset.mem_filter.mp h2).2
    · exact h1.2 (Finset.mem_filter.mp h2).2
  have hd' : Disjoint Y W := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    exact (by decide : (6 : ℕ) ≠ 8)
      ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hTotal := Finset.card_le_univ (X ∪ (Y ∪ W))
  rw [Finset.card_union_of_disjoint hd,Finset.card_union_of_disjoint hd',ZMod.card,hY,hW] at hTotal
  omega

theorem mode4_receiver_half [Fintype F] {f : F} {s : Dart T} (hs : s ∈ P.mode4At f)
    (hE : ∀ t, Function.Injective (R.edge (P.1 t))) :
    R.angleWeight (P.receiver s) = 1/2 := by
  have h := (Finset.mem_filter.mp hs).2
  apply R.angleWeight_two_long _ (P.gap s 1)
  · intro he
    exact P.gap_opposite_sector_ne_source hE s ((P.receiver_face s).symm.trans (congrArg Sigma.fst he))
  · exact P.receiver_vertex s
  · rw [P.receiver_vertex]
    exact h.1.2.1
  · rw [P.receiver_face,h.2]
    exact P.mode4_face_is_long hs
  · exact (P.2 s.1).length.ge

theorem mode4_receiver_set [Fintype F] (hE : ∀ t, Function.Injective (R.edge (P.1 t))) (f : F) :
    ∃ B : Finset (ZMod (R.len f)), B.card = (P.mode4At f).card ∧
      (∀ j ∈ B, R.angleWeight ⟨f,j⟩ ≤ 1/2) ∧
      (∀ j ∈ B, ¬R.IsOctagon (R.opposite ⟨f,j⟩) ∧ ¬R.IsOctagon (R.opposite ⟨f,j-1⟩)) := by
  classical
  let φ (u : P.mode4At f) :=
    faceIndex f (P.receiver u.val) ((P.receiver_face _).trans (Finset.mem_filter.mp u.property).2.2)
  have hφ : Function.Injective φ := by
    intro a b he
    have hh := congrArg (fun k : ZMod (R.len f) => (⟨f,k⟩ : R.Side)) he
    simp only [φ,faceIndex_mk] at hh
    exact Subtype.ext (P.receiver_injective_on_degree_two hE
      (Finset.mem_filter.mp a.property).2.1.2.1 (Finset.mem_filter.mp b.property).2.1.2.1 hh)
  let B := Finset.univ.map (⟨φ,hφ⟩ : P.mode4At f ↪ ZMod (R.len f))
  have hB : B.card = (P.mode4At f).card := by simp [B]
  have helper (j : ZMod (R.len f)) (hj : j ∈ B) :
      ∃ s ∈ P.mode4At f, (⟨f,j⟩ : R.Side) = P.receiver s := by
    obtain ⟨s,_,hs⟩ := Finset.mem_map.mp hj
    exact ⟨s.val,s.property,(congrArg (fun k : ZMod (R.len f) => (⟨f,k⟩ : R.Side)) hs).symm.trans (faceIndex_mk _ _ _)⟩
  refine ⟨B,hB,?_,?_⟩
  · intro j hj
    obtain ⟨s,hs,he⟩ := helper j hj
    rw [he,P.mode4_receiver_half hs hE]
  · intro j hj
    obtain ⟨s,hs,he⟩ := helper j hj
    have hd := (Finset.mem_filter.mp hs).2.1.2.1
    exact ⟨P.receiver_unmarked hE s hd _ (Or.inl he),
      P.receiver_unmarked hE s hd _ (Or.inr (congrArg R.prevSide he))⟩

theorem Q_le_face_length [Fintype F] (f : F) (hf : 12 ≤ R.len f) :
    R.faceQ f ≤ (R.len f : ℚ) := by
  letI : NeZero (R.len f) := ⟨(R.positive f).ne'⟩
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod (R.len f))))
    (fun j _ => R.angleWeight_le_one ⟨f,j⟩ hf)
  simpa [faceQ,ZMod.card] using h

theorem A_nonnegative (f : F) : 0 ≤ R.faceA f := by
  unfold faceA
  apply Finset.sum_nonneg
  intro j _
  split <;> norm_num

theorem full_nonregular_payment [Fintype F]
    (hL : R.HasAdmissibleLengths) (hS : R.SongFacialBounds)
    (hE : ∀ t, Function.Injective (R.edge (P.1 t)))
    (hEl : ∀ f, R.len f ≤ 16 → Function.Injective (R.edge f))
    (hsep : R.OctagonsSeparated)
    (hshared : ∀ f g, R.len f = 12 → R.IsOctagon g → R.sharedSides f g ≤ 2)
    (hAllReg : ∀ f, R.len f = 12 → R.octSides f = 6 → ∃ t, P.1 t = f)
    (f : F) (hf : 12 ≤ R.len f) (hn : f ∉ Set.range P.1) :
    R.faceU f + (3/2) * ((P.mode4At f).card : ℚ) ≤
      6 * faceSlack (R.faceU f) (R.faceA f) (R.faceQ f) := by
  have ha := A_nonnegative (R := R) f
  have hQ := Q_le_face_length (R := R) f hf
  have hb := P.mode4_side_count hE f
  have hb' : (2 : ℚ)*((P.mode4At f).card : ℚ) + R.hexSides f + R.octSides f ≤ R.len f := by exact_mod_cast hb
  have hp : 0 ≤ ((P.mode4At f).card : ℚ) := by positivity
  obtain ⟨B,hB,hW,hBno⟩ := P.mode4_receiver_set hE f
  obtain ⟨_,⟨k,hk⟩⟩ := hL f
  rcases (show R.len f = 12 ∨ R.len f = 14 ∨ R.len f = 16 ∨ 18 ≤ R.len f by omega) with h12 | h14 | h16 | h18
  · have ho : R.octSides f < 6 := by
      have hlo := (hS.atTwelve f h12).2
      by_contra h
      have he : R.octSides f = 6 := by omega
      exact hn (hAllReg f h12 he)
    have hQ' := R.Q_twelve_refined hsep f h12 ho (fun g hg => hshared f g h12 hg)
      (R.no_self_opposite_of_edge_injective f (hEl f (by omega))) B hBno hW
    rw [hB] at hQ'
    rw [R.faceU_twelve hS f h12]
    exact nonregular_twelve _ ho _ _ _ ha hp hQ'
  · have hd : (R.len f : ℚ) = 14 := by exact_mod_cast h14
    rcases R.faceU_fourteen hS f h14 with ⟨hhPair,hu⟩ | hu
    · have hh : R.hexSides f = 2 := congrArg Prod.fst hhPair
      have ho : R.octSides f = 4 := congrArg Prod.snd hhPair
      have hQ' := R.Q_fourteen_exceptional f h14 hh ho
        (R.no_self_opposite_of_edge_injective f (hEl f (by omega)))
      have hb4 : ((P.mode4At f).card : ℚ) ≤ 4 := by
        rw [hh,ho,hd] at hb'
        norm_num at hb'
        linarith
      rw [hu]
      have hchk : charge 14 2 4 = (5/3 : ℚ) := by norm_num [charge]
      rw [←hchk]
      exact nonregular_fourteen_exceptional _ _ _ ha hb4 hQ'
    · rw [hd] at hb' hQ
      have hb7 : ((P.mode4At f).card : ℚ) ≤ 7 := by
        have hpos : 0 ≤ (R.hexSides f : ℚ) + R.octSides f := by positivity
        linarith
      exact nonregular_fourteen_generic _ _ _ _ hu ha hb7 hQ
  · have hd : (R.len f : ℚ) = 16 := by exact_mod_cast h16
    have hx := R.faceQ_with_disjoint_zero_half f hf ∅ B (by simp) (by simp) hW
    simp only [Finset.card_empty,Nat.cast_zero,sub_zero,hB,hd] at hx
    exact nonregular_sixteen _ _ _ _ (R.faceU_sixteen hS f h16) ha hp hx
  · have hdd : (18 : ℚ) ≤ R.len f := by exact_mod_cast h18
    have hb0 : ((P.mode4At f).card : ℚ) ≤ (R.len f : ℚ)/2 := by
      have : 0 ≤ (R.hexSides f : ℚ) + R.octSides f := by positivity
      linarith
    exact nonregular_large _ _ _ _ _ hdd (R.faceU_large hS f h18) ha hb0 hQ

#print axioms full_nonregular_payment
end ChartSystem
end Ribbon
end OSP.Thrackle
