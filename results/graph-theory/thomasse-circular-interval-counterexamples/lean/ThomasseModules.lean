import ThomasseBase
namespace OSP.Thomasse
open Finset

def Homogeneous (r : ℕ) (M : Finset (Vertex r)) : Prop :=
  ∀ z ∉ M, ∀ a ∈ M, ∀ b ∈ M,
    (arc r z a ↔ arc r z b) ∧ (arc r a z ↔ arc r b z)

def translate (r : ℕ) (M : Finset (Vertex r)) (p : Vertex r) : Finset (Vertex r) :=
  M.map (Equiv.addRight p).toEmbedding

lemma translate_mem (r : ℕ) (M : Finset (Vertex r)) (p z : Vertex r) :
    z∈translate r M p ↔ z-p∈M := by
  unfold translate
  constructor
  · rintro hz
    obtain ⟨a,ha,he⟩ := Finset.mem_map.mp hz
    change a+p=z at he
    rwa [←he,add_sub_cancel_right]
  · intro hz
    exact Finset.mem_map.mpr ⟨z-p,hz,by change z-p+p=z; abel⟩

lemma translate_card (r : ℕ) (M : Finset (Vertex r)) (p : Vertex r) :
    (translate r M p).card=M.card := Finset.card_map _

lemma translate_homogeneous (r : ℕ) (M : Finset (Vertex r)) (hM : Homogeneous r M)
    (p : Vertex r) : Homogeneous r (translate r M p) := by
  intro z hz a ha b hb
  simp only [translate_mem] at hz ha hb
  have H := hM (z-p) hz (a-p) ha (b-p) hb
  have h₁ := arc_translate r p (z-p) (a-p)
  have h₂ := arc_translate r p (z-p) (b-p)
  have h₃ := arc_translate r p (a-p) (z-p)
  have h₄ := arc_translate r p (b-p) (z-p)
  simp only [sub_add_cancel] at h₁ h₂ h₃ h₄
  exact ⟨h₁.trans (H.1.trans h₂.symm), h₃.trans (H.2.trans h₄.symm)⟩

lemma union_homogeneous (r : ℕ) (M N : Finset (Vertex r))
    (hM : Homogeneous r M) (hN : Homogeneous r N) (hI : ∃ p, p∈M ∧ p∈N) :
    Homogeneous r (M∪N) := by
  obtain ⟨p,hp,hp'⟩ := hI
  intro z hz a ha b hb
  have hzM : z∉M := fun h=>hz (Finset.mem_union_left _ h)
  have hzN : z∉N := fun h=>hz (Finset.mem_union_right _ h)
  have H (x : Vertex r) (hx : x∈M∪N) :
      (arc r z x ↔ arc r z p) ∧ (arc r x z ↔ arc r p z) := by
    rcases Finset.mem_union.mp hx with H|H
    · exact hM z hzM x H p hp
    · exact hN z hzN x H p hp'
  exact ⟨(H a ha).1.trans (H b hb).1.symm,(H a ha).2.trans (H b hb).2.symm⟩

lemma proper_nontriv_max (r : ℕ)
    (h : ∃ M : Finset (Vertex r), Homogeneous r M ∧ 1<M.card ∧ M≠univ) :
    ∃ M : Finset (Vertex r), Homogeneous r M ∧ 1<M.card ∧ M≠univ ∧
       ∀ N : Finset (Vertex r), Homogeneous r N → 1<N.card → N≠univ → N.card≤M.card := by
  classical
  let C := (univ : Finset (Finset (Vertex r))).filter (fun M=>Homogeneous r M ∧ 1<M.card ∧ M≠univ)
  have hc : C.Nonempty := by
    obtain ⟨M,hM,hm,hp⟩ := h
    exact ⟨M,by simp [C,hM,hm,hp]⟩
  obtain ⟨M,hM,hmax⟩ := C.exists_max_image Finset.card hc
  have H : Homogeneous r M ∧ 1<M.card ∧ M≠univ := by simpa [C] using hM
  exact ⟨M,H.1,H.2.1,H.2.2,fun N hN hNn hNp=>hmax N (by simp [C,hN,hNn,hNp])⟩

lemma distinct_translates_unite (r : ℕ) (M : Finset (Vertex r))
    (hM : Homogeneous r M) (hm : 1<M.card)
    (hmax : ∀ N : Finset (Vertex r), Homogeneous r N → 1<N.card → N≠univ → N.card≤M.card)
    (p q : Vertex r) (hne : translate r M p ≠ translate r M q)
    (hI : ∃ x, x∈translate r M p ∧ x∈translate r M q) :
    translate r M p ∪ translate r M q=univ := by
  let A := translate r M p
  let B := translate r M q
  have hcardA : A.card=M.card := translate_card r M p
  have hcardB : B.card=M.card := translate_card r M q
  have hstrict : A ⊂ A∪B := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.subset_union_left,?_⟩
    intro he
    have hsub : B⊆A := he ▸ Finset.subset_union_right
    have hh : B=A := Finset.eq_of_subset_of_card_le hsub (by omega)
    exact hne hh.symm
  have hs := Finset.card_lt_card hstrict
  by_contra H
  have huu := union_homogeneous r A B (translate_homogeneous r M hM p) (translate_homogeneous r M hM q) hI
  have hh := hmax (A∪B) huu (by omega) H
  omega

lemma translate_one_forces_univ (r : ℕ) (M : Finset (Vertex r)) (h0 : (0:Vertex r)∈M)
    (h : translate r M 1=M) : M=univ := by
  have hcast (k : ℕ) : (k:Vertex r)∈M := by
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [←h,Nat.cast_succ,translate_mem,add_sub_cancel_right]
      exact ih
  apply Finset.eq_univ_of_forall
  intro z
  simpa only [ZMod.natCast_zmod_val] using hcast z.val

#print axioms distinct_translates_unite
end OSP.Thomasse
