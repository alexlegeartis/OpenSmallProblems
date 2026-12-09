import AcuteSixPairs
open scoped BigOperators
namespace OSP.Borsuk

theorem six_original_closed (j : Fin 6) (s : ℝ) :
    IsClosed {x : Fin 6 → ℝ | SixAxisOriginal j s x} := by
  let f : (Fin 6 → ℝ) → ℝ := fun x => s*x j
  have hf : Continuous f := continuous_const.mul (continuous_apply j)
  unfold SixAxisOriginal
  rw [Set.ofPred_and,Set.ofPred_and]
  apply (isClosed_le continuous_const hf).inter
  apply IsClosed.inter
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter (fun i => isClosed_le (continuous_apply i).abs hf)
  · rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro e
    change IsClosed {x : Fin 6 → ℝ | (∀ i,(e i)^2=1) → (∏ i,e i)=1 →
      (∑ i,e i*x i) ≤ 2*(s*x j)}
    by_cases he : ∀ i, (e i)^2=1
    · by_cases hp : (∏ i,e i)=1
      · simp only [he,hp,forall_const]
        exact isClosed_le (continuous_finsetSum Finset.univ
          (fun i _ => (continuous_const (y:=e i)).mul (continuous_apply i)))
          ((continuous_const (y:=(2:ℝ))).mul hf)
      · simp only [hp,false_implies,implies_true,Set.ofPred_true,isClosed_univ]
    · simp only [he,false_implies,Set.ofPred_true,isClosed_univ]

def sixCornerShift (e : EvenWord 6) (i j : Fin 6) (b : Bool) : Set (Fin 6 → ℝ) :=
  let E (k : Fin 6) := wordSign (e.1 k)
  {x | i ≠ j ∧ E j = wordSign b ∧
    CornerValid (signedFrame E x) ∧ signedFrame E x i ≤ 0 ∧
    blockHalf 6*signedFrame E x i ≤ signedFrame E x j-
      (∑ k ∈ others i j,signedFrame E x k)}

theorem six_corner_shift_closed (e : EvenWord 6) (i j : Fin 6) (b : Bool) :
    IsClosed (sixCornerShift e i j b) := by
  let E (k : Fin 6) := wordSign (e.1 k)
  change IsClosed {x | i ≠ j ∧ E j = wordSign b ∧ CornerValid (signedFrame E x) ∧
    signedFrame E x i ≤ 0 ∧ blockHalf 6*signedFrame E x i ≤ signedFrame E x j-
        (∑ k ∈ others i j,signedFrame E x k)}
  by_cases hi : i ≠ j
  · by_cases hb : E j = wordSign b
    · simp only [hb,true_and,Set.ofPred_and]
      have hconst : {x : Fin 6 → ℝ | i ≠ j} = Set.univ := by
        ext x
        exact iff_true_intro hi
      rw [hconst,Set.univ_inter]
      have hf (k : Fin 6) : Continuous (fun x => signedFrame E x k) := by
        exact (continuous_apply k).comp (signedFrame_continuous E)
      exact ((corner_valid_closed 6).preimage (signedFrame_continuous E)).inter
        ((isClosed_le (hf i) continuous_const).inter
          (isClosed_le (continuous_const.mul (hf i))
            ((hf j).sub (continuous_finsetSum _ (fun k _ => hf k)))))
    · simp [hb]
  · simp [hi]

def sixAxisSet (j : Fin 6) (b : Bool) : Set (Fin 6 → ℝ) :=
  {x | SixAxisOriginal j (wordSign b) x} ∪ ⋃ e : EvenWord 6, ⋃ i : Fin 6, sixCornerShift e i j b

def sixLabelSet (l : AcuteLabel 6) : Set (Fin 6 → ℝ) :=
  match l with
  | Sum.inl (j,b) => sixAxisSet j b
  | Sum.inr e => {x | RetainedCorner (signedFrame (fun j => wordSign (e.1 j)) x)}

theorem six_label_closed (l : AcuteLabel 6) : IsClosed (sixLabelSet l) := by
  cases l with
  | inl z =>
    obtain ⟨j,b⟩ := z
    exact (six_original_closed j (wordSign b)).union
      (isClosed_iUnion_of_finite (fun e => isClosed_iUnion_of_finite (fun i =>
        six_corner_shift_closed e i j b)))
  | inr e => exact (retained_closed 6).preimage (signedFrame_continuous _)

theorem six_shift_witness {x : Fin 6 → ℝ} {j : Fin 6} {b : Bool}
    (h : x ∈ ⋃ e : EvenWord 6, ⋃ i : Fin 6, sixCornerShift e i j b) :
    ∃ a, SixShiftAxes j (wordSign b*x j) a x ∧ (0 < a → (∏ i,coordSign x i) = -1) := by
  obtain ⟨e,h⟩ := Set.mem_iUnion.mp h
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
  let E (k : Fin 6) := wordSign (e.1 k)
  change i ≠ j ∧ E j = wordSign b ∧ CornerValid (signedFrame E x) ∧
    signedFrame E x i ≤ 0 ∧ _ at hi
  obtain ⟨hij,he,hc,hn,ht⟩ := hi
  have he₂ (k : Fin 6) : (E k)^2=1 := wordSign_sq _
  have hh := transfer_to_original_tail hij he₂ hc hn ht
  rw [he] at hh
  refine ⟨_,hh,fun ha => ?_⟩
  exact corner_transfer_parity he₂ e.2 hc (by linarith only [ha])

theorem six_label_acute (l : AcuteLabel 6) {x y : Fin 6 → ℝ}
    (hx : x ∈ sixLabelSet l) (hy : y ∈ sixLabelSet l) : 0 ≤ coordinatesDot x y := by
  cases l with
  | inl z =>
    obtain ⟨j,b⟩ := z
    have hx : x ∈ sixAxisSet j b := hx
    have hy : y ∈ sixAxisSet j b := hy
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · have hs : wordSign b=1 ∨ wordSign b = -1 := sq_eq_one_iff.mp (wordSign_sq b)
      let E (i : Fin 6) := if i=j then wordSign b else 1
      have hE (i : Fin 6) : (E i)^2=1 := by by_cases h:i=j <;> simp [E,h,wordSign_sq]
      have h := circular_axis_acute (six_original_circular hx hs) (six_original_circular hy hs)
      exact (signedFrame_dot (ε:=E) (x:=x) (y:=y) hE) ▸ h
    · obtain ⟨_,h,hp⟩ := six_shift_witness hy
      exact six_original_shift_acute (wordSign_sq b) hx h hp
    · obtain ⟨_,h,hp⟩ := six_shift_witness hx
      simpa only [coordinatesDot,mul_comm] using six_original_shift_acute (wordSign_sq b) hy h hp
    · obtain ⟨_,h,hp⟩ := six_shift_witness hx
      obtain ⟨_,h',hp'⟩ := six_shift_witness hy
      exact six_shift_shift_acute (wordSign_sq b) h h' hp hp'
  | inr e =>
    have h := retained_corner_acute
      (show RetainedCorner (signedFrame (fun j => wordSign (e.1 j)) x) from hx)
      (show RetainedCorner (signedFrame (fun j => wordSign (e.1 j)) y) from hy)
    rwa [signedFrame_dot (fun i => wordSign_sq (e.1 i))] at h

theorem six_cover (x : Fin 6 → ℝ) : ∃ l : AcuteLabel 6, x ∈ sixLabelSet l := by
  rcases original_or_corner x with h|h
  · obtain ⟨j,s,h,hO⟩ := h
    rcases h with rfl|rfl
    · exact ⟨Sum.inl (j,false),Or.inl hO⟩
    · exact ⟨Sum.inl (j,true),Or.inl hO⟩
  · obtain ⟨ε,hs,he,hvalid⟩ := h
    obtain ⟨e,he'⟩ := signedWord hs he
    rw [← he'] at hvalid
    let E (k : Fin 6) := wordSign (e.1 k)
    by_cases hR : RetainedCorner (signedFrame E x)
    · exact ⟨Sum.inr e,hR⟩
    · unfold RetainedCorner at hR
      have h' := not_and.mp hR hvalid
      push Not at h'
      obtain ⟨i,hi,j,hji,hj⟩ := h'
      refine ⟨Sum.inl (j,e.1 j),Or.inr (Set.mem_iUnion.mpr ⟨e,Set.mem_iUnion.mpr ⟨i,?_⟩⟩)⟩
      exact ⟨Ne.symm hji,rfl,hvalid,hi.le,hj.le⟩

theorem block_six : ClosedAcute 6 44 :=
  closed_acute_from_labels (by simpa using acute_label_card_bound 6 (by decide))
    sixLabelSet
    six_label_closed six_cover (fun l _ hx _ hy => six_label_acute l hx hy)

#print axioms block_six
end OSP.Borsuk
