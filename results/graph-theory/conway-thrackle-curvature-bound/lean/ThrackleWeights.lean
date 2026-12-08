import ThrackleSongFaces

namespace OSP.Thrackle
namespace Ribbon
open scoped BigOperators
variable {V E F : Type*} [Fintype E] [DecidableEq V] {G : PlaneGraph V E} (R : Ribbon G F)

abbrev LongFace := {f : F // 12 ≤ R.len f}
abbrev LongAt (v : V) := Σ f : R.LongFace, {k : ZMod (R.len f.val) // R.vertex f.val k = v}

noncomputable def longCount [Fintype F] (v : V) : ℕ :=
  ∑ f ∈ (Finset.univ.filter fun f : F => 12 ≤ R.len f), R.cornersAt v f

noncomputable def longCornerTable (v : V) (f : R.LongFace) : ℕ := R.cornersAt v f.val

noncomputable def angleWeight [Fintype F] (s : R.Side) : ℚ :=
  let v := R.vertex s.1 s.2
  if G.degree v = 2 then 1/(R.longCount v : ℚ) else 0

theorem longCount_eq_longCorners [Fintype F] [Fintype R.LongFace] (v : V) :
    R.longCount v = longCorners R.longCornerTable v := by
  classical
  let L := Finset.univ.filter fun f : F => 12 ≤ R.len f
  let e : R.LongFace ≃ L :=
    { toFun := fun f => ⟨f.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.property⟩⟩
      invFun := fun f => ⟨f.val,(Finset.mem_filter.mp f.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold longCount longCorners longCornerTable
  rw [← Finset.sum_coe_sort]
  exact (Equiv.sum_comp e (fun f : L => R.cornersAt v f.val)).symm

theorem longCount_as_card [Fintype F] (v : V) :
    Nat.card (R.LongAt v) = R.longCount v := by
  classical
  letI : Fintype R.LongFace := Fintype.ofFinite _
  letI (f : R.LongFace) : NeZero (R.len f.val) := ⟨(R.positive f.val).ne'⟩
  letI (f : R.LongFace) : Fintype {k : ZMod (R.len f.val) // R.vertex f.val k = v} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma,R.longCount_eq_longCorners]
  apply Finset.sum_congr rfl
  intro f _
  rw [longCornerTable,← R.cornersAt_eq_card,Nat.card_eq_fintype_card]

def longAtEmbed (v : V) : R.LongAt v ↪ {s : R.Side // R.vertex s.1 s.2 = v} where
  toFun := fun s => ⟨⟨s.1.val,s.2.val⟩,s.2.property⟩
  inj' := by
    intro x y h
    have hc := congrArg (fun x : {s : R.Side // R.vertex s.1 s.2 = v} => x.val) h
    rcases x with ⟨f,i⟩
    rcases y with ⟨g,j⟩
    have hg : f = g := Subtype.ext (congrArg Sigma.fst hc)
    subst g
    have hk : i = j := Subtype.ext (by simpa using hc)
    subst j
    rfl

noncomputable def allCornersEquiv (v : V) : {s : R.Side // R.vertex s.1 s.2 = v} ≃ ZMod (G.degree v) := by
  let f := fun s : {s : R.Side // R.vertex s.1 s.2 = v} => R.corners s.val
  have hf (s : {s : R.Side // R.vertex s.1 s.2 = v}) : (f s).1 = v :=
    (R.corner_vertex _ _).trans s.property
  let g := fun s => (hf s) ▸ (f s).2
  have hbuild (w : Σ q : V, ZMod (G.degree q)) (hw : w.1 = v) :
      (⟨v, hw ▸ w.2⟩ : Σ q : V, ZMod (G.degree q)) = w := by
    cases w with
    | mk a b =>
      change a = v at hw
      cases hw
      rfl
  have hg (s) : (⟨v,g s⟩ : Σ q : V, ZMod (G.degree q)) = f s := hbuild _ (hf s)
  apply Equiv.ofBijective g
  constructor
  · intro x y he
    have he' := congrArg (fun t => (⟨v,t⟩ : Σ q : V, ZMod (G.degree q))) he
    rw [hg,hg] at he'
    exact Subtype.ext (R.corners.injective he')
  · intro k
    let s := R.corners.symm ⟨v,k⟩
    have he : R.corners s = ⟨v,k⟩ := R.corners.apply_symm_apply _
    have hs : R.vertex s.1 s.2 = v := (R.corner_vertex _ _).symm.trans (congrArg Sigma.fst he)
    have hh := (hg ⟨s,hs⟩).trans he
    exact ⟨⟨s,hs⟩,by simpa using hh⟩

theorem longCount_le_degree [Fintype F] (v : V) (hv : 0 < G.degree v) :
    R.longCount v ≤ G.degree v := by
  exact R.long_corner_count_le_degree _ _ hv

theorem longCount_pos_of_angle [Fintype F] (s : R.Side) (hs : 12 ≤ R.len s.1) :
    0 < R.longCount (R.vertex s.1 s.2) := by
  classical
  letI (f : F) : NeZero (R.len f) := ⟨(R.positive f).ne'⟩
  letI : Fintype (R.LongAt (R.vertex s.1 s.2)) := Fintype.ofFinite _
  rw [← R.longCount_as_card,Nat.card_eq_fintype_card]
  exact Fintype.card_pos_iff.mpr ⟨⟨⟨s.1,hs⟩,⟨s.2,rfl⟩⟩⟩

theorem longCount_eq_two [Fintype F] (s t : R.Side) (hne : s ≠ t)
    (hv : R.vertex s.1 s.2 = R.vertex t.1 t.2)
    (hd : G.degree (R.vertex s.1 s.2) = 2)
    (hs : 12 ≤ R.len s.1) (ht : 12 ≤ R.len t.1) :
    R.longCount (R.vertex s.1 s.2) = 2 := by
  classical
  letI (f : F) : NeZero (R.len f) := ⟨(R.positive f).ne'⟩
  let v := R.vertex s.1 s.2
  letI : Fintype (R.LongAt v) := Fintype.ofFinite _
  let x : R.LongAt v := ⟨⟨s.1,hs⟩,⟨s.2,rfl⟩⟩
  let y : R.LongAt v := ⟨⟨t.1,ht⟩,⟨t.2,hv.symm⟩⟩
  have hxy : x ≠ y := fun h => hne (congrArg (fun a => (R.longAtEmbed v a).val) h)
  let e : Bool ↪ R.LongAt v :=
    ⟨fun b => if b then x else y, by intro b c h; cases b <;> cases c <;> simp_all⟩
  have hb := Fintype.card_le_of_embedding e
  rw [← Nat.card_eq_fintype_card (α := R.LongAt v),R.longCount_as_card] at hb
  change G.degree v = 2 at hd
  have hL : R.longCount v ≤ 2 := (R.longCount_le_degree v (by rw [hd]; decide)).trans_eq hd
  simpa using Nat.le_antisymm hL (by simpa using hb)

theorem longCount_eq_one [Fintype F] (s t : R.Side)
    (hv : R.vertex s.1 s.2 = R.vertex t.1 t.2)
    (hd : G.degree (R.vertex s.1 s.2) = 2)
    (hs : 12 ≤ R.len s.1) (ht : R.len t.1 < 12) :
    R.longCount (R.vertex s.1 s.2) = 1 := by
  classical
  let v := R.vertex s.1 s.2
  letI (f : F) : NeZero (R.len f) := ⟨(R.positive f).ne'⟩
  letI : NeZero (G.degree v) := ⟨by change G.degree (R.vertex s.1 s.2) ≠ 0; omega⟩
  letI : Fintype (R.LongAt v) := Fintype.ofFinite _
  letI : Fintype {s : R.Side // R.vertex s.1 s.2 = v} := Fintype.ofFinite _
  let e := R.longAtEmbed v
  have hn : ¬ Function.Surjective e := by
    intro h
    obtain ⟨y,hy⟩ := h ⟨t,hv.symm⟩
    have hyy := congrArg (fun x : {s : R.Side // R.vertex s.1 s.2 = v} => x.val.1) hy
    change y.1.val = t.1 at hyy
    exact (Nat.not_le_of_gt ht) (hyy ▸ y.1.property)
  have hlt := Fintype.card_lt_of_injective_not_surjective e e.injective hn
  rw [Fintype.card_congr (R.allCornersEquiv v),ZMod.card,← Nat.card_eq_fintype_card,
    R.longCount_as_card] at hlt
  have hpos := R.longCount_pos_of_angle s hs
  change G.degree v = 2 at hd
  change 0 < R.longCount v at hpos
  change R.longCount v = 1
  omega

theorem angleWeight_nonnegative [Fintype F] (s : R.Side) : 0 ≤ R.angleWeight s := by
  simp only [angleWeight]
  split_ifs <;> positivity

theorem angleWeight_le_one [Fintype F] (s : R.Side) (hs : 12 ≤ R.len s.1) :
    R.angleWeight s ≤ 1 := by
  simp only [angleWeight]
  split_ifs
  · have hpos := R.longCount_pos_of_angle s hs
    have hq : (1:ℚ) ≤ R.longCount (R.vertex s.1 s.2) := by exact_mod_cast hpos
    exact div_le_one_of_le₀ hq (by positivity)
  · norm_num

theorem angleWeight_zero [Fintype F] (s : R.Side) (hd : G.degree (R.vertex s.1 s.2) ≠ 2) :
    R.angleWeight s = 0 := by simp [angleWeight,hd]

theorem angleWeight_two_long [Fintype F] (s t : R.Side) (hne : s ≠ t)
    (hv : R.vertex s.1 s.2 = R.vertex t.1 t.2)
    (hd : G.degree (R.vertex s.1 s.2) = 2)
    (hs : 12 ≤ R.len s.1) (ht : 12 ≤ R.len t.1) :
    R.angleWeight s = 1/2 := by
  simp [angleWeight,hd,R.longCount_eq_two s t hne hv hd hs ht]

theorem angleWeight_other_short [Fintype F] (s t : R.Side)
    (hv : R.vertex s.1 s.2 = R.vertex t.1 t.2)
    (hd : G.degree (R.vertex s.1 s.2) = 2)
    (hs : 12 ≤ R.len s.1) (ht : R.len t.1 < 12) :
    R.angleWeight s = 1 := by
  simp [angleWeight,hd,R.longCount_eq_one s t hv hd hs ht]

noncomputable def faceQ [Fintype F] (f : F) : ℚ :=
  letI : NeZero (R.len f) := ⟨(R.positive f).ne'⟩
  ∑ j : ZMod (R.len f), R.angleWeight ⟨f,j⟩

noncomputable def faceA (f : F) : ℚ :=
  letI : NeZero (R.len f) := ⟨(R.positive f).ne'⟩
  ∑ j : ZMod (R.len f), if 4 ≤ G.degree (R.vertex f j) then 1 else 0

theorem sum_on_corners [Fintype V] (f : F) (w : V → ℚ) :
    letI : NeZero (R.len f) := ⟨(R.positive f).ne'⟩
    (∑ k : ZMod (R.len f), w (R.vertex f k)) =
      ∑ v : V, (R.cornersAt v f : ℚ) * w v := by
  classical
  letI : NeZero (R.len f) := ⟨(R.positive f).ne'⟩
  have h (v : V) : (R.cornersAt v f : ℚ) * w v =
      ∑ k : ZMod (R.len f), if R.vertex f k = v then w v else 0 := by
    rw [← Finset.sum_filter]
    simp [cornersAt,nsmul_eq_mul]
  simp only [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp

theorem faceQ_eq_table [Fintype V] [Fintype F] [Fintype R.LongFace] (f : R.LongFace) :
    R.faceQ f.val = totalFaceWeight G.degree R.longCornerTable f := by
  classical
  unfold faceQ
  simp only [angleWeight]
  rw [R.sum_on_corners f.val (fun v => if G.degree v = 2 then 1/(R.longCount v : ℚ) else 0)]
  unfold totalFaceWeight
  apply Finset.sum_congr rfl
  intro v _
  simp only [cornerPayment,longCornerTable,← R.longCount_eq_longCorners]
  split_ifs <;> ring

theorem faceA_eq_table [Fintype V] (f : R.LongFace) :
    R.faceA f.val = highCorners G.degree R.longCornerTable f := by
  classical
  unfold faceA
  rw [R.sum_on_corners f.val (fun v => if 4 ≤ G.degree v then (1 : ℚ) else 0)]
  unfold highCorners
  apply Finset.sum_congr rfl
  intro v _
  simp only [longCornerTable]
  split_ifs <;> ring

theorem sum_long_faceU [Fintype F] [Fintype R.LongFace]
    (hs : R.HasAdmissibleLengths) (hn : R.ShortFaceNeighbors) :
    (∑ f : R.LongFace, R.faceU f.val) =
      2*(Fintype.card E : ℚ)-10*(Fintype.card F : ℚ) := by
  classical
  let L := Finset.univ.filter fun f : F => 12 ≤ R.len f
  let e : R.LongFace ≃ L :=
    { toFun := fun f => ⟨f.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.property⟩⟩
      invFun := fun f => ⟨f.val,(Finset.mem_filter.mp f.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    _ = ∑ f : L, R.faceU f.val := (Equiv.sum_comp e (fun f : L => R.faceU f.val))
    _ = ∑ f : F, R.faceU f := by
      rw [Finset.sum_coe_sort]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro f _ hf
      have ht : ¬ 12 ≤ R.len f := fun h => hf (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      simp [faceU,ht]
    _ = _ := R.sum_actual_faceU hs hn

#print axioms OSP.Thrackle.Ribbon.angleWeight_two_long
end Ribbon
end OSP.Thrackle
