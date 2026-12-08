import ThrackleOtherPayment
import ThrackleComponents
import ThrackleCoreAssemble

namespace OSP.Thrackle
open scoped BigOperators Classical

namespace Ribbon
variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]
  [DecidableEq V] [DecidableEq E] [DecidableEq F]
  {G : PlaneGraph V E} (R : Ribbon G F)

def IsRegular (f : F) : Prop := R.len f = 12 ∧ R.octSides f = 6

abbrev RegLong := {f : R.LongFace // R.IsRegular f.val}
abbrev NonregLong := {f : R.LongFace // ¬ R.IsRegular f.val}

noncomputable def charts (hS : R.SongFacialBounds) : R.ChartSystem R.RegLong :=
  ⟨⟨fun x => x.val.val, fun x y h => Subtype.ext (Subtype.ext h)⟩,
    fun x => Classical.choice (hS.regularChart x.val.val x.property.1 x.property.2)⟩

noncomputable def slack (f : F) : ℚ := faceSlack (R.faceU f) (R.faceA f) (R.faceQ f)

theorem long_sum_faceU :
    (∑ f : R.LongFace, R.faceU f.val) = ∑ f : F, R.faceU f := by
  have h := (Fintype.sum_subtype_add_sum_subtype (fun f : F => 12 ≤ R.len f) R.faceU)
  have hzero : (∑ f : {f : F // ¬12 ≤ R.len f}, R.faceU f.val) = 0 := by
    apply Finset.sum_eq_zero
    intro f _
    exact if_neg f.property
  rw [hzero,add_zero] at h
  exact h

theorem open_branch_U_le_slack (hS : R.SongFacialBounds) (hL : R.HasAdmissibleLengths)
    (hmin : ∀ v, 2 ≤ G.degree v)
    (hVs : ∀ f, R.len f ≤ 16 → Function.Injective (R.vertex f))
    (hEs : ∀ f, R.len f ≤ 16 → Function.Injective (R.edge f))
    (hsep : R.OctagonsSeparated) (H : ShortCycleSparsity G.Adjacent)
    (hNoOctDec : ∀ q : R.Side, R.IsDecagon q.1 → ¬R.IsOctagon (R.opposite q))
    (hshared : ∀ f g, R.len f = 12 → R.IsOctagon g → R.sharedSides f g ≤ 2)
    (hopen : ∀ t : R.RegLong, ∃ s : Dart R.RegLong, (R.charts hS).mate s = s ∧
      Relation.ReflTransGen (PatchAdj (R.charts hS).mate) s.1 t) :
    (∑ f : R.LongFace, R.faceU f.val) ≤
      6 * ((∑ f : R.LongFace, R.slack f.val) + ∑ v, vertexSlack G.degree R.longCornerTable v) := by
  classical
  let P := R.charts hS
  have hV (t : R.RegLong) : Function.Injective (R.vertex (P.1 t)) := hVs _ (by
    change R.len t.val.val ≤ 16
    have := t.property.1
    omega)
  have hE (t : R.RegLong) : Function.Injective (R.edge (P.1 t)) := hEs _ (by
    change R.len t.val.val ≤ 16
    have := t.property.1
    omega)
  have hOct (f : F) (hf : R.IsOctagon f) : Function.Injective (R.vertex f) :=
    hVs f (by unfold Ribbon.IsOctagon at hf; omega)
  have hu (t : R.RegLong) : R.octSides (P.1 t) = 6 := t.property.2
  have hAll (f : F) (hf : R.len f = 12) (ho : R.octSides f = 6) :
      ∃ t, P.1 t = f := ⟨⟨⟨f,hf.ge⟩,hf,ho⟩,rfl⟩
  have hPatch := P.physical_patch_boundary_count (R.octagonData hOct) hsep H hmin hOct hV hE hopen
  let B := (Finset.univ : Finset (Dart R.RegLong)).filter (fun s => P.mate s = s)
  let M2 := (Finset.univ : Finset (Dart R.RegLong)).filter P.Mode2
  let M4 := (Finset.univ : Finset (Dart R.RegLong)).filter P.Mode4
  let r13 : ℚ := ∑ s : Dart R.RegLong, if P.Mode1 s ∨ P.Mode3 s then 1 else 0
  have hB : (B.card : ℚ) ≤ r13 + M2.card + M4.card := by
    have hpt (s : Dart R.RegLong) :
        (if P.mate s = s then (1 : ℚ) else 0) ≤
          (if P.Mode1 s ∨ P.Mode3 s then 1 else 0) +
          (if P.Mode2 s then 1 else 0) + (if P.Mode4 s then 1 else 0) := by
      by_cases hb : P.mate s = s
      · rcases (P.mode_exhaustive hS hL hmin hE s).mp hb with h | h | h | h
        · simp only [hb,if_true,show P.Mode1 s ∨ P.Mode3 s from Or.inl h]
          split_ifs <;> norm_num
        · simp only [hb,h,if_true]
          split_ifs <;> norm_num
        · simp only [hb,if_true,show P.Mode1 s ∨ P.Mode3 s from Or.inr h]
          split_ifs <;> norm_num
        · simp only [hb,h,if_true]
          split_ifs <;> norm_num
      · rw [if_neg hb]
        positivity
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Dart R.RegLong))) (fun s _ => hpt s)
    simp only [Finset.sum_add_distrib,← Finset.sum_filter] at hsum
    simpa [B,M2,M4,r13,← Finset.sum_filter] using hsum
  have hPatch' : (Fintype.card R.RegLong : ℚ) ≤ 3*(B.card : ℚ) := by exact_mod_cast hPatch
  have hPatch'' : (Fintype.card R.RegLong : ℚ) ≤ 3*(r13+M2.card+M4.card) := by linarith
  have h13 : (3/2 : ℚ)*r13 ≤ 6*(∑ t : R.RegLong, R.slack t.val.val) := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset R.RegLong)) (fun t _ =>
      P.full_regular_payment hS hL hu hmin hE hNoOctDec t)
    rw [← Finset.mul_sum] at h
    have he : (3/2 : ℚ)*r13 = ∑ t : R.RegLong, ∑ j : Fin 3,
        if P.Mode1 (t,j) ∨ P.Mode3 (t,j) then (3/2 : ℚ) else 0 := by
      unfold r13
      rw [Finset.mul_sum,Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro k _
      split <;> norm_num
    rw [he]
    exact h
  have h2 : (3/2 : ℚ)*(M2.card : ℚ) ≤ 6*(∑ v, vertexSlack G.degree R.longCornerTable v) :=
    P.full_vertex_payment hmin hE hNoOctDec hOct hsep
  have h4 : (∑ f : R.NonregLong, ((P.mode4At f.val.val).card : ℚ)) = M4.card := by
    let Target := (Finset.univ : Finset F).filter (fun f => 12 ≤ R.len f ∧ ¬R.IsRegular f)
    have hmap : ∀ s ∈ M4, P.gapOpposite s ∈ Target := by
      intro s hs
      have hm : P.Mode4 s := (Finset.mem_filter.mp hs).2
      have hn : s ∈ P.mode4At (P.gapOpposite s) := by simp [ChartSystem.mode4At,hm]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm.2.2.1,?_⟩
      intro hr
      obtain ⟨t,ht⟩ := hAll _ hr.1 hr.2
      exact P.mode4_nonregular hV hE hn t ht
    have h := Finset.sum_fiberwise_of_maps_to (g := P.gapOpposite) hmap (fun _ => (1 : ℚ))
    have hsum (f : F) : (∑ s ∈ M4.filter (fun s => P.gapOpposite s = f), (1 : ℚ)) =
        ((P.mode4At f).card : ℚ) := by simp [M4,ChartSystem.mode4At,Finset.filter_filter]
    simp only [hsum,Finset.sum_const,nsmul_eq_mul,mul_one] at h
    letI : Fintype {f : F // 12 ≤ R.len f ∧ ¬R.IsRegular f} := Fintype.ofFinite _
    let e : R.NonregLong ≃ {f : F // 12 ≤ R.len f ∧ ¬R.IsRegular f} :=
      { toFun := fun f => ⟨f.val.val,f.val.property,f.property⟩
        invFun := fun f => ⟨⟨f.val,f.property.1⟩,f.property.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.sum_equiv e (fun f => ((P.mode4At f.val.val).card : ℚ)) (fun f => ((P.mode4At f.val).card : ℚ)) (fun _ => rfl)]
    have he' := Finset.sum_subtype (F := inferInstance) (p := fun f : F => 12 ≤ R.len f ∧ ¬R.IsRegular f)
      Target (by intro f; simp [Target]) (fun f => ((P.mode4At f).card : ℚ))
    exact he'.symm.trans h
  have hN : (∑ f : R.NonregLong, R.faceU f.val.val) + (3/2)*(M4.card : ℚ) ≤
      6*(∑ f : R.NonregLong, R.slack f.val.val) := by
    have hn (f : R.NonregLong) : f.val.val ∉ Set.range P.1 := by
      rintro ⟨t,ht⟩
      exact f.property (ht ▸ t.property)
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset R.NonregLong)) (fun f _ =>
      P.full_nonregular_payment hL hS hE hEs hsep hshared hAll f.val.val f.val.property (hn f))
    rw [Finset.sum_add_distrib,← Finset.mul_sum,h4,← Finset.mul_sum] at h
    exact h
  have hUreg : (∑ f : R.RegLong, R.faceU f.val.val) = (Fintype.card R.RegLong : ℚ)/2 := by
    have h (t : R.RegLong) : R.faceU t.val.val = 1/2 := R.faceU_regular hS _ t.property.1 t.property.2
    simp [h,nsmul_eq_mul,div_eq_mul_inv]
  have hU := Fintype.sum_subtype_add_sum_subtype (fun f : R.LongFace => R.IsRegular f.val)
    (fun f => R.faceU f.val)
  have hSlack := Fintype.sum_subtype_add_sum_subtype (fun f : R.LongFace => R.IsRegular f.val)
    (fun f => R.slack f.val)
  rw [←hU,←hSlack,hUreg]
  linarith


theorem actual_ribbon_bound (k : ℕ) (hS : R.SongFacialBounds) (hL : R.HasAdmissibleLengths)
    (hmin : ∀ v, 2 ≤ G.degree v) (hG : G.Connected)
    (hVs : ∀ f, R.len f ≤ 16 → Function.Injective (R.vertex f))
    (hEs : ∀ f, R.len f ≤ 16 → Function.Injective (R.edge f))
    (hsep : R.OctagonsSeparated) (H : ShortCycleSparsity G.Adjacent)
    (hNoOctDec : ∀ q : R.Side, R.IsDecagon q.1 → ¬R.IsOctagon (R.opposite q))
    (hshared : ∀ f g, R.len f = 12 → R.IsOctagon g → R.sharedSides f g ≤ 2)
    (hn : R.ShortFaceNeighbors)
    (hpay : ∀ v, G.degree v = 2 → 0 < R.longCount v)
    (heuler : (Fintype.card V : ℚ) - Fintype.card E + Fintype.card F = k) :
    CountBranch (Fintype.card V) (Fintype.card E) k := by
  classical
  let P := R.charts hS
  have hV (t : R.RegLong) : Function.Injective (R.vertex (P.1 t)) := hVs _ (by
    change R.len t.val.val ≤ 16
    have := t.property.1
    omega)
  have hE (t : R.RegLong) : Function.Injective (R.edge (P.1 t)) := hEs _ (by
    change R.len t.val.val ≤ 16
    have := t.property.1
    omega)
  have hOct (f : F) (hf : R.IsOctagon f) : Function.Injective (R.vertex f) :=
    hVs f (by unfold Ribbon.IsOctagon at hf; omega)
  by_cases hc : ∃ t : R.RegLong, P.ClosedAt t
  · left
    obtain ⟨t,ht⟩ := hc
    exact_mod_cast (P.closed_component_ratio hG hmin hOct hV hE t ht).le
  · right
    have hopen (t : R.RegLong) :
        ∃ s : Dart R.RegLong, P.mate s = s ∧ Relation.ReflTransGen (PatchAdj P.mate) s.1 t := by
      have hnot : ¬P.ClosedAt t := fun h => hc ⟨t,h⟩
      unfold ChartSystem.ClosedAt at hnot
      push_neg at hnot
      obtain ⟨s,hR,hfix⟩ := hnot
      exact ⟨s,hfix,(componentSetoid P.mate P.mate_involutive).iseqv.symm hR⟩
    exact R.close_actual_open_cost k hL hn hmin hpay heuler
      (R.open_branch_U_le_slack hS hL hmin hVs hEs hsep H hNoOctDec hshared hopen)

#print axioms actual_ribbon_bound
#print axioms open_branch_U_le_slack
end Ribbon
end OSP.Thrackle
