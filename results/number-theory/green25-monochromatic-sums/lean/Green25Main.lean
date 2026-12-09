import Green25Density

open scoped BigOperators
namespace OSP.Green25

theorem count_equiv_filter {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (P : B → Prop) [DecidablePred P] :
    ((Finset.univ : Finset A).filter (fun a => P (e a))).card =
      ((Finset.univ : Finset B).filter P).card := by
  classical
  have hs : ((Finset.univ : Finset A).filter (fun a => P (e a))).image e =
      (Finset.univ : Finset B).filter P := by
    ext b
    constructor
    · intro hb
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2⟩
    · intro hb
      exact Finset.mem_image.mpr ⟨e.symm b,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,by simpa only [e.apply_symm_apply] using (Finset.mem_filter.mp hb).2⟩,
        e.apply_symm_apply b⟩
  rw [← hs,Finset.card_image_of_injective _ e.injective]

theorem range_count_from_fin (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range n).filter P).card =
      ((Finset.univ : Finset (Fin n)).filter (fun x : Fin n => P x.val)).card := by
  have hs : ((Finset.univ : Finset (Fin n)).filter (fun x : Fin n => P x.val)).image Fin.val =
      (Finset.range n).filter P := by
    ext a
    constructor
    · intro ha
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr x.isLt,(Finset.mem_filter.mp hx).2⟩
    · intro ha
      obtain ⟨hx,hP⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_image.mpr ⟨⟨a,Finset.mem_range.mp hx⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hP⟩,rfl⟩
  rw [←hs,Finset.card_image_of_injective _ Fin.val_injective]

noncomputable def zmodFin (M : ℕ) [NeZero M] : ZMod M ≃ Fin M := by
  refine Equiv.ofBijective (fun a => ⟨a.val,ZMod.val_lt a⟩) ⟨?_,?_⟩
  · intro a b h
    have hv := congrArg Fin.val h
    rw [← ZMod.natCast_zmod_val a,← ZMod.natCast_zmod_val b]
    exact congrArg (fun n : ℕ => (n : ZMod M)) hv
  · intro f
    exact ⟨(f.val : ZMod M),Fin.ext (ZMod.val_natCast_of_lt f.isLt)⟩

noncomputable def goodFin (H m d : ℕ) (δ u : ℝ) : Finset (Fin (H*(2^m)^d)) := by
  classical
  exact Finset.univ.filter (fun x : Fin (H*(2^m)^d) => ∀ k, 1 ≤ k → k+1 ≤ m →
    normAt m d x.val k ≤ (d:ℝ)/4 + Real.sqrt (d*u) ∧
      (closeCount m d x.val k δ : ℝ) ≤ 8*δ*d)

theorem good_fin_half (H m d : ℕ) (hd : 0 < d)
    (δ u : ℝ) (hδ : 0 ≤ δ) (hu : 0 ≤ u)
    (hprob : ((m-1 : ℕ) : ℝ)*(Real.exp (-8*u)+Real.exp (-δ*d)) ≤ 1/2) :
    H*(2^m)^d ≤ 2 * (goodFin H m d δ u).card := by
  classical
  let M : ℕ := H*(2^m)^d
  let T := goodFin H m d δ u
  let K : Finset (Fin (m-1)) := Finset.univ
  let A (k : ℕ) : Finset (Fin M) := Finset.univ.filter
    (fun x : Fin M => (d:ℝ)/4 + Real.sqrt (d*u) ≤ normAt m d x.val k)
  let B (k : ℕ) : Finset (Fin M) := Finset.univ.filter
    (fun x : Fin M => 8*δ*d ≤ (closeCount m d x.val k δ : ℝ))
  let U := K.biUnion (fun k => A (k.val+1) ∪ B (k.val+1))
  have hU (x : Fin M) : x ∈ T ∪ U := by
    by_cases ht : x ∈ T
    · exact Finset.mem_union_left _ ht
    · have hf : ¬ ∀ k, 1 ≤ k → k+1 ≤ m →
        normAt m d x.val k ≤ (d:ℝ)/4 + Real.sqrt (d*u) ∧
          (closeCount m d x.val k δ : ℝ) ≤ 8*δ*d := by simpa [T,goodFin] using ht
      push Not at hf
      obtain ⟨k,h1,h2,h⟩ := hf
      let j : Fin (m-1) := ⟨k-1,by omega⟩
      have hj : j.val+1 = k := by dsimp [j]; omega
      apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      refine ⟨j,Finset.mem_univ _,?_⟩
      rw [hj]
      by_cases hm : normAt m d x.val k ≤ (d:ℝ)/4 + Real.sqrt (d*u)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h hm).le⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (lt_of_not_ge hm).le⟩)
  have htot : M ≤ T.card + U.card := by
    calc
      M = (Finset.univ : Finset (Fin M)).card := by simp
      _ ≤ (T ∪ U).card := Finset.card_le_card (fun x _ => hU x)
      _ ≤ _ := Finset.card_union_le _ _
  have h1 : (U.card : ℝ) ≤ (M:ℝ)*(((m-1:ℕ):ℝ)*(Real.exp (-8*u)+Real.exp (-δ*d))) := by
    have h' : (U.card : ℝ) ≤ ∑ k ∈ K, (((A (k.val+1) ∪ B (k.val+1)).card : ℕ) : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s:=K) (t:=fun k => A (k.val+1) ∪ B (k.val+1)))
    refine h'.trans ?_
    calc
      _ ≤ ∑ k ∈ K, (M:ℝ)*(Real.exp (-8*u)+Real.exp (-δ*d)) := by
        apply Finset.sum_le_sum
        intro k hk
        have hk' := k.isLt
        have hkm : k.val+1+1 ≤ m := by omega
        have ha := residue_upper_count H m d (k.val+1) hkm hd u hu
        have hb := residue_close_count H m d (k.val+1) hkm δ hδ
        have hc : (((A (k.val+1) ∪ B (k.val+1)).card : ℕ) : ℝ) ≤
            (A (k.val+1)).card + (B (k.val+1)).card := by
          exact_mod_cast Finset.card_union_le (A (k.val+1)) (B (k.val+1))
        exact hc.trans (by
          change ((A (k.val+1)).card : ℝ) ≤ (M:ℝ)*Real.exp (-8*u) at ha
          change ((B (k.val+1)).card : ℝ) ≤ (M:ℝ)*Real.exp (-δ*d) at hb
          linarith only [ha,hb])
      _ = _ := by simp [K,nsmul_eq_mul]; ring
  have hhalf := h1.trans (mul_le_mul_of_nonneg_left hprob (by positivity : (0:ℝ) ≤ M))
  have hc : (M:ℝ) ≤ (T.card:ℝ) + (U.card:ℝ) := by exact_mod_cast htot
  have hfin : (M:ℝ) ≤ 2*(T.card:ℝ) := by linarith only [hhalf,hc]
  exact_mod_cast hfin

#print axioms good_fin_half
end OSP.Green25
