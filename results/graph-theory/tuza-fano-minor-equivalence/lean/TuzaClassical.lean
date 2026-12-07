import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Real.Sqrt
set_option linter.unusedSectionVars false
namespace OSP.Tuza
open Finset
variable {V : Type} [DecidableEq V]
abbrev H (V : Type) := Finset (Finset V)
def induced (h : H V) (A : Finset V) : H V := h.filter (· ⊆ A)
def packs (p h : H V) : Prop := p ⊆ h ∧ (p : Set (Finset V)).PairwiseDisjoint id
noncomputable def n (h : H V) : ℕ := by
  classical
  exact (h.powerset.filter (packs · h)).sup card
def covers (a : Finset V) (h : H V) : Prop := ∀ e ∈ h, ¬ Disjoint a e
def good (C : ℝ) (h : H V) : Prop := ∃ a, covers a h ∧ (a.card : ℝ) ≤ C * n h

lemma le_n {p h : H V} (hp : packs p h) : p.card ≤ n h := by
  classical
  exact Finset.le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr hp.1,hp⟩)

lemma attain (h : H V) : ∃ p, packs p h ∧ p.card = n h := by
  classical
  have hm : (∅ : H V) ∈ h.powerset.filter (packs · h) := by exact mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [packs, Set.PairwiseDisjoint, Set.Pairwise]⟩
  obtain ⟨p,hp,he⟩ := exists_mem_eq_sup (s := h.powerset.filter (packs · h)) ⟨∅,hm⟩ card
  exact ⟨p,(mem_filter.mp hp).2,he.symm⟩

lemma nmono {h j : H V} (hj : h ⊆ j) : n h ≤ n j := by
  obtain ⟨p,hp,he⟩ := attain h
  rw [← he]
  exact le_n ⟨hp.1.trans hj,hp.2⟩

lemma induced_mono (h : H V) {A B : Finset V} (hh : A ⊆ B) : induced h A ⊆ induced h B := by
  exact fun _ he => mem_filter.mpr ⟨(mem_filter.mp he).1,(mem_filter.mp he).2.trans hh⟩

lemma joint {h j : H V} {A B : Finset V} (hab : Disjoint A B)
    (h0 : ∅ ∉ h) : n (induced h A) + n (induced j B) ≤ n (h ∪ j) := by
  obtain ⟨p,hp,hep⟩ := attain (induced h A)
  obtain ⟨q,hq,heq⟩ := attain (induced j B)
  have hc : ∀ e ∈ p, ∀ f ∈ q, Disjoint e f := fun e he f hf =>
    hab.mono (mem_filter.mp (hp.1 he)).2 (mem_filter.mp (hq.1 hf)).2
  have hd : Disjoint p q := by
    rw [disjoint_left]
    intro e he hf
    have hz : e = ∅ := disjoint_self.mp (hc e he e hf)
    exact h0 (hz ▸ (mem_filter.mp (hp.1 he)).1)
  rw [← hep,← heq,← card_union_of_disjoint hd]
  refine le_n ⟨?_,?_⟩
  · intro e he
    rcases mem_union.mp he with he|he
    · exact mem_union_left _ (mem_filter.mp (hp.1 he)).1
    · exact mem_union_right _ (mem_filter.mp (hq.1 he)).1
  · intro e he f hf hne
    rcases mem_union.mp he with he|he <;> rcases mem_union.mp hf with hf|hf
    · exact hp.2 he hf hne
    · exact hc e he f hf
    · exact (hc f hf e he).symm
    · exact hq.2 he hf hne

lemma cover_patch {a b d A B A' B' : Finset V} {h j : H V}
    (hh : ∀ e ∈ h, e ⊆ A) (hj : ∀ e ∈ j, e ⊆ B)
    (hA : A \ d ⊆ A') (hB : B \ d ⊆ B')
    (ha : covers a (induced h A')) (hb : covers b (induced j B')) :
    covers (d ∪ a ∪ b) (h ∪ j) := by
  intro e he hd
  have hdis : Disjoint d e := hd.mono_left (by intro x hx; simp [hx])
  rcases mem_union.mp he with he|he
  · apply ha e (mem_filter.mpr ⟨he,?_⟩) (hd.mono_left (by intro x hx; simp [hx]))
    intro x hx
    exact hA (mem_sdiff.mpr ⟨hh e he hx, fun hxd => disjoint_left.mp hdis hxd hx⟩)
  · apply hb e (mem_filter.mpr ⟨he,?_⟩) (hd.mono_left (by intro x hx; simp [hx]))
    intro x hx
    exact hB (mem_sdiff.mpr ⟨hj e he hx, fun hxd => disjoint_left.mp hdis hxd hx⟩)

lemma card_cost (a b d : Finset V) : ((d ∪ a ∪ b).card : ℝ) ≤ d.card + a.card + b.card := by
  have h := card_union_le (d ∪ a) b
  have i := card_union_le d a
  exact_mod_cast (show (d ∪ a ∪ b).card ≤ d.card + a.card + b.card by omega)

lemma induced_all {A : Finset V} {h : H V} (hh : ∀ e ∈ h, e ⊆ A) :
    induced h A = h := by
  ext e
  simp [induced]
  exact fun he => hh e he

lemma one_special {C : ℝ} (hC : 0 ≤ C) {h j : H V} {A B : Finset V}
    (hh : ∀ e ∈ h, e ⊆ A) (hj : ∀ e ∈ j, e ⊆ B)
    (hs : A ∩ B ∈ h) (_hj0 : ∅ ∉ j)
    (H : ∀ R, good C (induced h R)) (J : ∀ R, good C (induced j R))
    (hg : n (h ∪ j) = n (induced h (A \ B)) + n (induced j (B \ A)) + 1)
    (hc : ∀ x ∈ A ∩ B,
      n (induced h ((A \ B) ∪ {x})) > n (induced h (A \ B))) :
    good C (h ∪ j) := by
  obtain ⟨a,ha,hac⟩ := H A
  rw [induced_all hh] at ha hac
  obtain ⟨x,hxa,hxs⟩ := not_disjoint_iff.mp (ha _ hs)
  have hxA := (mem_inter.mp hxs).1
  have hxB := (mem_inter.mp hxs).2
  have h1 : Disjoint A (B \ A) := by rw [disjoint_left]; intro z hz hz'; exact (mem_sdiff.mp hz').2 hz
  have h2 : Disjoint ((A \ B) ∪ {x}) (B.erase x) := by
    simp [disjoint_left, and_imp]; grind
  have hin := joint h1 (show ∅ ∉ h by
    intro h0
    have := ha ∅ h0
    simp at this) (j := j)
  rw [induced_all hh,hg] at hin
  have hjn := joint h2 (j := j) (h := h) (show ∅ ∉ h by
    intro h0
    have := ha ∅ h0
    simp at this)
  rw [hg] at hjn
  have hjle : n (induced j (B.erase x)) ≤ n (induced j (B \ A)) := by have := hc x hxs; omega
  obtain ⟨b,hb,hbc⟩ := J (B.erase x)
  refine ⟨a ∪ b,?_,?_⟩
  · intro e he hd
    rcases mem_union.mp he with he|he
    · exact ha e he (hd.mono_left subset_union_left)
    · have hxne : x ∉ e := fun hxe => disjoint_left.mp hd (mem_union_left _ hxa) hxe
      exact hb e (mem_filter.mpr ⟨he,fun y hy => mem_erase.mpr ⟨by aesop,hj e he hy⟩⟩)
        (hd.mono_left subset_union_right)
  · have hl : n h ≤ n (induced h (A \ B)) + 1 := by omega
    have ht : n h + n (induced j (B.erase x)) ≤ n (h ∪ j) := by omega
    have he : ((a ∪ b).card : ℝ) ≤ a.card + b.card := by exact_mod_cast card_union_le a b
    have ht' : (n h : ℝ) + n (induced j (B.erase x)) ≤ n (h ∪ j) := by exact_mod_cast ht
    calc
      _ ≤ (a.card : ℝ) + b.card := he
      _ ≤ C * ((n h : ℝ) + n (induced j (B.erase x))) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left ht' hC


theorem gluing {C : ℝ} (hC : 2 ≤ C) {h j : H V} {A B : Finset V}
    (hh : ∀ e ∈ h, e ⊆ A) (hj : ∀ e ∈ j, e ⊆ B)
    (h0 : ∅ ∉ h) (j0 : ∅ ∉ j) (hs : (A ∩ B).card ≤ 3)
    (he : (A ∩ B).card = 3 → A ∩ B ∈ h ∧ A ∩ B ∈ j)
    (H : ∀ R, good C (induced h R)) (J : ∀ R, good C (induced j R)) :
    good C (h ∪ j) := by
  let S := A ∩ B
  let a0 := A \ B
  let b0 := B \ A
  let k := n (induced h a0)
  let l := n (induced j b0)
  let m := n (h ∪ j)
  have hp : ∀ R T, Disjoint R T → n (induced h R) + n (induced j T) ≤ m :=
    fun _ _ hd => joint hd h0
  have hkl : k+l ≤ m := hp a0 b0 (by
    rw [disjoint_left]; intro x xa xb; exact (mem_sdiff.mp xa).2 (mem_sdiff.mp xb).1)
  have patch : ∀ (d R T : Finset V), A \ d ⊆ R → B \ d ⊆ T →
      (d.card : ℝ) + C * n (induced h R) + C*n (induced j T) ≤ C*m →
      good C (h ∪ j) := by
    intro d R T hR hT hcost
    obtain ⟨a,ha,ha'⟩ := H R
    obtain ⟨b,hb,hb'⟩ := J T
    refine ⟨d ∪ a ∪ b, cover_patch hh hj hR hT ha hb, ?_⟩
    linarith [card_cost a b d]
  have hfulla : n h + l ≤ m := by
    have := hp A b0 (by rw [disjoint_left]; intro x xa xb; exact (mem_sdiff.mp xb).2 xa)
    simpa only [induced_all hh] using this
  have hfullb : k + n j ≤ m := by
    have := hp a0 B (by rw [disjoint_left]; intro x xa xb; exact (mem_sdiff.mp xa).2 xb)
    simpa only [induced_all hj] using this
  by_cases hg0 : m = k+l
  · apply patch ∅ A B (by simp) (by simp)
    have hka : (n h : ℝ) ≤ k := by exact_mod_cast (show n h ≤ k by omega)
    have hlb : (n j : ℝ) ≤ l := by exact_mod_cast (show n j ≤ l by omega)
    rw [induced_all hh,induced_all hj,hg0]
    simp
    nlinarith [mul_le_mul_of_nonneg_left hka (show 0 ≤ C by linarith),
       mul_le_mul_of_nonneg_left hlb (show 0 ≤ C by linarith)]
  by_cases easy : ((S.card : ℝ) ≤ C*((m : ℝ)-k-l))
  · apply patch S a0 b0
    · intro x hx; rcases mem_sdiff.mp hx with ⟨hxa,hxs⟩
      exact mem_sdiff.mpr ⟨hxa,fun hxb => hxs (mem_inter.mpr ⟨hxa,hxb⟩)⟩
    · intro x hx; rcases mem_sdiff.mp hx with ⟨hxb,hxs⟩
      exact mem_sdiff.mpr ⟨hxb,fun hxa => hxs (mem_inter.mpr ⟨hxa,hxb⟩)⟩
    · change (S.card : ℝ) + C*k+C*l ≤ C*m
      linarith
  have hg1 : m = k+l+1 := by
    by_contra hn
    have hx : (k : ℝ)+l+2 ≤ m := by exact_mod_cast (show k+l+2 ≤ m by omega)
    have hs' : (S.card : ℝ) ≤ 3 := by exact_mod_cast hs
    have := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ m-k-l by linarith) (show 0 ≤ C by linarith)
    exact easy (by linarith)
  have hS3 : S.card = 3 := by
    by_contra hn
    have hx : (k : ℝ)+l+1 = m := by exact_mod_cast hg1.symm
    have hs' : (S.card : ℝ) ≤ 2 := by exact_mod_cast (show S.card ≤ 2 by change S.card ≤ 3 at hs; omega)
    exact easy (by rw [← hx]; ring_nf; linarith)
  let fa := fun x => n (induced h (a0 ∪ {x}))
  let fb := fun x => n (induced j (b0 ∪ {x}))
  have ham : ∀ x, k ≤ fa x := fun _ => nmono (induced_mono h subset_union_left)
  have hbm : ∀ x, l ≤ fb x := fun _ => nmono (induced_mono j subset_union_left)
  by_cases flat : ∃ x ∈ S, fa x = k ∧ fb x = l
  · obtain ⟨x,hxs,hxa,hxb⟩ := flat
    apply patch (S.erase x) (a0 ∪ {x}) (b0 ∪ {x})
    · intro y hy
      simp only [mem_sdiff,mem_union,mem_singleton,mem_erase] at hy ⊢
      rcases eq_or_ne y x with e|e
      · exact Or.inr e
      · apply Or.inl; apply mem_sdiff.mpr; exact ⟨hy.1,fun b => hy.2 ⟨e,mem_inter.mpr ⟨hy.1,b⟩⟩⟩
    · intro y hy
      simp only [mem_sdiff,mem_union,mem_singleton,mem_erase] at hy ⊢
      rcases eq_or_ne y x with e|e
      · exact Or.inr e
      · apply Or.inl; apply mem_sdiff.mpr; exact ⟨hy.1,fun a => hy.2 ⟨e,mem_inter.mpr ⟨a,hy.1⟩⟩⟩
    · change ((S.erase x).card : ℝ) + C*fa x+C*fb x ≤ C*m
      have hcard : ((S.erase x).card : ℝ) = 2 := by
        exact_mod_cast (show (S.erase x).card = 2 by rw [card_erase_of_mem hxs,hS3])
      rw [hcard,hxa,hxb,hg1]
      push_cast
      linarith
  have hop : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ (k < fa x ∧ l < fb y) := by
    intro x hx y hy hxy hinc
    have hd : Disjoint (a0 ∪ {x}) (b0 ∪ {y}) := by
      rw [disjoint_left]
      intro z hz hz'
      simp only [mem_union,mem_singleton] at hz hz'
      rcases hz with hz|rfl <;> rcases hz' with hz'|rfl
      · exact (mem_sdiff.mp hz).2 (mem_sdiff.mp hz').1
      · exact (mem_sdiff.mp hz).2 (mem_inter.mp hy).2
      · exact (mem_sdiff.mp hz').2 (mem_inter.mp hx).1
      · exact hxy rfl
    have := hp _ _ hd
    change fa x + fb y ≤ m at this
    omega
  have increase : ∀ x ∈ S, k < fa x ∨ l < fb x := by
    intro x hx
    have := ham x
    have := hbm x
    by_contra! hh
    exact flat ⟨x,hx,by omega,by omega⟩
  have hone : (∀ x ∈ S, k < fa x) ∨ (∀ x ∈ S, l < fb x) := by
    by_cases ha : ∀ x ∈ S, k < fa x
    · exact Or.inl ha
    · push Not at ha
      obtain ⟨x,hx,hx'⟩ := ha
      have hb := (increase x hx).resolve_left (not_lt.mpr hx')
      right
      intro y hy
      rcases eq_or_ne y x with rfl|hyx
      · exact hb
      · exact (increase y hy).resolve_left (fun i => hop y hy x hx hyx ⟨i,hb⟩)
  rcases hone with ho|ho
  · exact one_special (by linarith) hh hj (he hS3).1 j0 H J hg1 ho
  · rw [union_comm]
    exact one_special (by linarith) hj hh (by simpa [inter_comm] using (he hS3).2) h0 J H
      (by rw [union_comm]; change m = l+k+1; omega) (fun x hx => ho x (by simpa only [inter_comm] using hx))

#print axioms gluing


local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev BV (d : ℕ) := Fin d → ZMod 2
abbrev Span {d : ℕ} (E : Finset (BV d)) := Submodule.span (ZMod 2) (E : Set (BV d))
def triangles {d : ℕ} (E : Finset (BV d)) : H (BV d) :=
  E.powerset.filter (fun e => e.card = 3 ∧ ∑ x ∈ e, x = 0)

lemma tri_mem {d : ℕ} {E e : Finset (BV d)} :
    e ∈ triangles E ↔ e ⊆ E ∧ e.card = 3 ∧ ∑ x ∈ e, x = 0 := by simp [triangles]

lemma tris_restrict {d : ℕ} {E R : Finset (BV d)} :
    induced (triangles E) R = triangles (E ∩ R) := by
  ext e
  simp only [induced,mem_filter,tri_mem]
  simp only [subset_iff,mem_inter]
  aesop

lemma binary_twice {d : ℕ} (x : BV d) : x+x=0 := by
  ext i
  change x i+x i=0
  have h : (2 : ZMod 2)=0 := by decide
  rw [← two_mul,h,zero_mul]

noncomputable def carrier {d : ℕ} (W : Submodule (ZMod 2) (BV d)) : Finset (BV d) :=
  by classical exact Finset.univ.filter (· ∈ W)

lemma carrier_mem {d : ℕ} {W : Submodule (ZMod 2) (BV d)} {x : BV d} :
    x ∈ carrier W ↔ x ∈ W := by classical simp [carrier]

lemma carrier_card {d : ℕ} (W : Submodule (ZMod 2) (BV d)) :
    (carrier W).card = 2^(Module.finrank (ZMod 2) W) := by
  classical
  let : Fintype W := Fintype.ofFinite W
  let e : W ≃ (Fin (Module.finrank (ZMod 2) W) → ZMod 2) :=
    (Module.finBasis (ZMod 2) W).equivFun.toEquiv
  have hc := Fintype.card_congr e
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card] at hc
  rw [← hc]
  rw [← Fintype.card_coe (carrier W)]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun x : BV d => @carrier_mem d W x)

lemma small_slice {d : ℕ} (W : Submodule (ZMod 2) (BV d)) {S : Finset (BV d)}
    (hW : S ⊆ carrier W) (h0 : 0 ∉ S) :
    S.card ≤ 2^(Module.finrank (ZMod 2) W)-1 := by
  classical
  have hle := Finset.card_le_card (show insert 0 S ⊆ carrier W by
    simp only [insert_subset_iff,carrier_mem,Submodule.zero_mem,true_and]
    exact hW)
  rw [card_insert_of_notMem h0,carrier_card] at hle
  omega

lemma slice_triangle {d : ℕ} (W : Submodule (ZMod 2) (BV d)) {S : Finset (BV d)}
    (hW : S ⊆ carrier W) (h0 : 0 ∉ S) (hD : Module.finrank (ZMod 2) W ≤ 2)
    (hS : S.card = 3) : ∑ x ∈ S, x = 0 := by
  classical
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp hS
  have hx : x ∈ W := carrier_mem.mp (hW (by simp))
  have hy : y ∈ W := carrier_mem.mp (hW (by simp))
  have hsum : x+y ∈ carrier W := carrier_mem.mpr (W.add_mem hx hy)
  have hnonx : x+y ≠ x := by
    intro he
    have : y=0 := add_left_cancel (he.trans (add_zero x).symm)
    exact h0 (by simp [this])
  have hnony : x+y ≠ y := by
    intro he
    have : x=0 := add_right_cancel (he.trans (zero_add y).symm)
    exact h0 (by simp [this])
  have hnonzero : x+y ≠ 0 := by
    intro he
    exact hxy (add_left_cancel (he.trans (binary_twice x).symm)).symm
  have hz' : x+y = z := by
    by_contra hz'
    have hnot : x+y ∉ ({x,y,z} : Finset (BV d)) := by simp [hnonx,hnony,hz']
    have hp := small_slice W (S := insert (x+y) {x,y,z})
      (by exact insert_subset_iff.mpr ⟨hsum,hW⟩)
      (by simp [Ne.symm hnonzero,h0])
    rw [card_insert_of_notMem hnot,hS] at hp
    interval_cases Module.finrank (ZMod 2) W <;> simp_all
  rw [sum_insert (by simp [hxy,hxz]), sum_insert (by simpa using hyz), sum_singleton, ← add_assoc, hz', binary_twice]


lemma tri_in_one_span {d : ℕ} {X Y e : Finset (BV d)} (he : e ∈ triangles (X ∪ Y)) :
    e ∈ triangles ((X ∪ Y) ∩ carrier (Span X)) ∨
      e ∈ triangles ((X ∪ Y) ∩ carrier (Span Y)) := by
  classical
  rcases tri_mem.mp he with ⟨heS,hec,hes⟩
  by_contra! hn
  have out : ∀ U : Submodule (ZMod 2) (BV d),
      e ∉ triangles ((X ∪ Y) ∩ carrier U) → ∃ x ∈ e, x ∉ U := by
    intro U hu
    by_contra! h
    exact hu (tri_mem.mpr ⟨fun x hx => mem_inter.mpr ⟨heS hx,carrier_mem.mpr (h x hx)⟩,hec,hes⟩)
  obtain ⟨x,hxe,hx⟩ := out (Span Y) hn.2
  obtain ⟨y,hye,hy⟩ := out (Span X) hn.1
  have src : ∀ z ∈ e, z ∈ Span X ∨ z ∈ Span Y := by
    intro z hz
    exact (mem_union.mp (heS hz)).imp (fun h => Submodule.subset_span h) (fun h => Submodule.subset_span h)
  have hx' := (src x hxe).resolve_right hx
  have hy' := (src y hye).resolve_left hy
  have hxy : x ≠ y := fun hh => hx (hh ▸ hy')
  have htwo : (e.erase x).card = 2 := by rw [card_erase_of_mem hxe,hec]
  have hyx : y ∈ e.erase x := mem_erase.mpr ⟨Ne.symm hxy,hye⟩
  have hone : ((e.erase x).erase y).card = 1 := by rw [card_erase_of_mem hyx,htwo]
  obtain ⟨z,hz⟩ := card_eq_one.mp hone
  have heq : e = insert x (insert y {z}) := by
    rw [← hz, insert_erase hyx, insert_erase hxe]
  have hze : z ∈ (e.erase x).erase y := by simp [hz]
  have hzy := (mem_erase.mp hze).1
  have hzx := (mem_erase.mp (mem_erase.mp hze).2).1
  have hze' := (mem_erase.mp (mem_erase.mp hze).2).2
  rw [heq,sum_insert (by simp [hxy, Ne.symm hzx]),sum_insert (by simpa using Ne.symm hzy),sum_singleton] at hes
  have hxadd : x = y+z := by
    calc
      x = x + 0 := (add_zero _).symm
      _ = x + (x + (y+z)) := by rw [hes]
      _ = y+z := by rw [← add_assoc,binary_twice,zero_add]
  have hyadd : y = x+z := by
    have hh : y + (x+z) = 0 := by simpa only [← add_assoc, add_comm y x] using hes
    calc
      y = y + 0 := (add_zero _).symm
      _ = y + (y + (x+z)) := by rw [hh]
      _ = x+z := by rw [← add_assoc,binary_twice,zero_add]
  rcases src z hze' with hz'|hz'
  · exact hy (hyadd.symm ▸ (Span X).add_mem hx' hz')
  · exact hx (hxadd.symm ▸ (Span Y).add_mem hy' hz')

def Sep {d : ℕ} (E : Finset (BV d)) : Prop :=
  ∃ X Y : Finset (BV d), Disjoint X Y ∧ X∪Y=E ∧
    let r := Module.finrank (ZMod 2) (Span X ⊓ Span Y : Submodule (ZMod 2) (BV d))
    r ≤ 2 ∧ 2^r-1 < X.card ∧ 2^r-1 < Y.card

theorem binary_gluing {d : ℕ} {E : Finset (BV d)} {C : ℝ}
    (hC : 2 ≤ C) (h0 : 0 ∉ E) (sep : Sep E)
    (proper : ∀ F ⊆ E, F.card < E.card → good C (triangles F)) :
    good C (triangles E) := by
  classical
  obtain ⟨X,Y,hd,rfl,hr,hx,hy⟩ := sep
  let E := X ∪ Y
  let W := Span X ⊓ Span Y
  let A := E ∩ carrier (Span X)
  let B := E ∩ carrier (Span Y)
  let S := A ∩ B
  have hs : S ⊆ carrier W := by
    intro v hv
    rcases mem_inter.mp hv with ⟨ha,hb⟩
    exact carrier_mem.mpr ⟨carrier_mem.mp (mem_inter.mp ha).2,carrier_mem.mp (mem_inter.mp hb).2⟩
  have hsubA : A ⊆ E := inter_subset_left
  have hsubB : B ⊆ E := inter_subset_left
  have hS0 : 0 ∉ S := fun z => h0 (hsubA (mem_inter.mp z).1)
  have hsc := small_slice W hs hS0
  have hex : ∃ x ∈ X, x ∉ carrier W := by
    by_contra! hn
    have h := small_slice W hn (fun hz => h0 (mem_union_left _ hz))
    exact (not_lt_of_ge h) hx
  have hey : ∃ y ∈ Y, y ∉ carrier W := by
    by_contra! hn
    have h := small_slice W hn (fun hz => h0 (mem_union_right _ hz))
    exact (not_lt_of_ge h) hy
  have hsltA : A.card < E.card := by
    obtain ⟨y,hyY,hyW⟩ := hey
    apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsubA,?_⟩
    intro he
    have hyA : y ∈ A := he.symm ▸ mem_union_right X hyY
    apply hyW
    exact carrier_mem.mpr ⟨carrier_mem.mp (mem_inter.mp hyA).2,Submodule.subset_span hyY⟩
  have hsltB : B.card < E.card := by
    obtain ⟨x,hxX,hxW⟩ := hex
    apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsubB,?_⟩
    intro he
    have hxB : x ∈ B := he.symm ▸ mem_union_left Y hxX
    apply hxW
    exact carrier_mem.mpr ⟨Submodule.subset_span hxX,carrier_mem.mp (mem_inter.mp hxB).2⟩
  have union_eq : triangles A ∪ triangles B = triangles E := by
    apply Subset.antisymm
    · intro e he
      rcases mem_union.mp he with he|he
      · obtain ⟨h1,h2,h3⟩ := tri_mem.mp he
        exact tri_mem.mpr ⟨h1.trans hsubA,h2,h3⟩
      · obtain ⟨h1,h2,h3⟩ := tri_mem.mp he
        exact tri_mem.mpr ⟨h1.trans hsubB,h2,h3⟩
    · intro e he
      exact mem_union.mpr (tri_in_one_span he)
  rw [← union_eq]
  apply gluing hC (fun _ h => (tri_mem.mp h).1) (fun _ h => (tri_mem.mp h).1)
  · simp [tri_mem]
  · simp [tri_mem]
  · have hw : Module.finrank (ZMod 2) W ≤ 2 := hr
    have hpow : 2^(Module.finrank (ZMod 2) W) ≤ 2^2 := Nat.pow_le_pow_right (by decide) hw
    change S.card ≤ 3
    omega
  · intro hSe
    have hz := slice_triangle W hs hS0 hr hSe
    exact ⟨tri_mem.mpr ⟨inter_subset_left,hSe,hz⟩,tri_mem.mpr ⟨inter_subset_right,hSe,hz⟩⟩
  · intro R
    rw [tris_restrict]
    exact proper _ (inter_subset_left.trans hsubA) (lt_of_le_of_lt (card_le_card inter_subset_left) hsltA)
  · intro R
    rw [tris_restrict]
    exact proper _ (inter_subset_left.trans hsubB) (lt_of_le_of_lt (card_le_card inter_subset_left) hsltB)

#print axioms binary_gluing


lemma tri_empty_not_mem {d : ℕ} (E : Finset (BV d)) : ∅ ∉ triangles E := by simp [tri_mem]

lemma good_of_empty {V : Type} [DecidableEq V] (C : ℝ) : good C (∅ : H V) := by
  refine ⟨∅,by simp [covers],?_⟩
  have hn : n (∅ : H V) = 0 := by
    obtain ⟨p,hp,hc⟩ := attain (∅ : H V)
    simpa [subset_empty.mp hp.1] using hc.symm
  simp [hn]

theorem good_of_card_le_three {d : ℕ} {E : Finset (BV d)} {C : ℝ} (hc : 2 ≤ C)
    (hE : E.card ≤ 3) : good C (triangles E) := by
  classical
  by_cases e : E ∈ triangles E
  · have ht : triangles E = {E} := by
      ext x
      simp only [mem_singleton]
      refine ⟨fun hx => eq_of_subset_of_card_le (tri_mem.mp hx).1 (by rw [(tri_mem.mp hx).2.1]; exact hE),?_⟩
      rintro rfl; exact e
    obtain ⟨x,hx⟩ := card_pos.mp (by rw [(tri_mem.mp e).2.1]; decide)
    have hn : 1 ≤ n (triangles E) := by
      have hp : packs {E} (triangles E) := by
        rw [ht]
        simp [packs, Set.PairwiseDisjoint,Set.Pairwise]
      simpa using le_n hp
    have hn' : (1 : ℝ) ≤ n (triangles E) := by exact_mod_cast hn
    refine ⟨{x},?_ ,?_⟩
    · intro y hy
      rw [ht,mem_singleton] at hy
      subst y
      simp [hx]
    · simp only [card_singleton, Nat.cast_one]
      nlinarith
  · have ht : triangles E = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have he := eq_of_subset_of_card_le (tri_mem.mp hx).1 (by rw [(tri_mem.mp hx).2.1]; exact hE)
      exact e (he ▸ hx)
    rw [ht]
    exact good_of_empty C

def Internal4 {d : ℕ} (E : Finset (BV d)) : Prop := E.card ≥ 4 ∧ ¬ Sep E

abbrev Class := ∀ d : ℕ, Finset (BV d) → Prop
def RestrClosed (K : Class) : Prop := ∀ d E F, K d E → F ⊆ E → K d F
def Universal (K : Class) (C : ℝ) : Prop :=
  ∀ d (E : Finset (BV d)), 0 ∉ E → K d E → good C (triangles E)

theorem counterexample_core {K : Class} (closed : RestrClosed K)
    {C : ℝ} (hC : 2 ≤ C) {d : ℕ} {E : Finset (BV d)}
    (h0 : 0 ∉ E) (hE : K d E) (bad : ¬ good C (triangles E)) :
    ∃ F ⊆ E, 0 ∉ F ∧ K d F ∧ Internal4 F ∧ ¬ good C (triangles F) := by
  classical
  induction hn : E.card using Nat.strong_induction_on generalizing E with
  | h s ih =>
    by_cases h : ∃ F ⊆ E, F.card < E.card ∧ ¬ good C (triangles F)
    · obtain ⟨F,hF,hFc,hFb⟩ := h
      obtain ⟨T,hT,hT0,hTk,hTi,hTb⟩ :=
        ih F.card (by omega) (fun z => h0 (hF z)) (closed d E F hE hF) hFb rfl
      exact ⟨T,hT.trans hF,hT0,hTk,hTi,hTb⟩
    · refine ⟨E,Subset.refl _,h0,hE,⟨?_,?_⟩,bad⟩
      · by_contra! hcap
        exact bad (good_of_card_le_three hC (by omega))
      · intro hsep
        apply bad (binary_gluing hC h0 hsep ?_)
        intro F hF hf
        by_contra! hbad
        exact h ⟨F,hF,hf,hbad⟩

theorem internal4_suffices {K : Class} (closed : RestrClosed K) {C : ℝ} (hC : 2 ≤ C)
    (localBound : ∀ d (E : Finset (BV d)), 0 ∉ E → K d E → Internal4 E →
      good C (triangles E)) : Universal K C := by
  intro d E h0 hE
  by_contra! hbad
  obtain ⟨F,_,hf0,hfk,hfi,hfb⟩ := counterexample_core closed hC h0 hE hbad
  exact hfb (localBound d F hf0 hfk hfi)

theorem good_mono {V : Type} [DecidableEq V] {h : H V} {C D : ℝ}
    (hCD : C ≤ D) : good C h → good D h := by
  rintro ⟨a,ha,ha'⟩
  exact ⟨a,ha,ha'.trans (mul_le_mul_of_nonneg_right hCD (by positivity))⟩

structure SeymourLeaves (FanoFree Regular Graphic Cographic FanoDual R10 : Class) : Prop where
  fanoMinorFreeRestriction : RestrClosed FanoFree
  graphicRegular : ∀ d E, 0 ∉ E → Graphic d E → Regular d E
  regularFanoMinorFree : ∀ d E, 0 ∉ E → Regular d E → FanoFree d E
  fanoMinorFreeInternal : ∀ d E, 0 ∉ E → Internal4 E → FanoFree d E →
    Regular d E ∨ FanoDual d E
  regularInternal : ∀ d E, 0 ∉ E → Internal4 E → Regular d E →
    Graphic d E ∨ Cographic d E ∨ R10 d E
  fanoDualNoTriangles : ∀ d E, 0 ∉ E → FanoDual d E → triangles E = ∅
  r10NoTriangles : ∀ d E, 0 ∉ E → R10 d E → triangles E = ∅

theorem graphic_counterexample_restriction
    {FanoFree Regular Graphic Cographic FanoDual R10 : Class}
    (sey : SeymourLeaves FanoFree Regular Graphic Cographic FanoDual R10)
    (nv : Universal Cographic 2) {C : ℝ} (hC : 2 ≤ C) {d : ℕ} {E : Finset (BV d)}
    (h0 : 0 ∉ E) (hE : FanoFree d E) (bad : ¬ good C (triangles E)) :
    ∃ F ⊆ E, 0 ∉ F ∧ Graphic d F ∧ ¬ good C (triangles F) := by
  obtain ⟨F,hF,hF0,hFk,hFi,hFb⟩ := counterexample_core sey.fanoMinorFreeRestriction hC h0 hE bad
  rcases sey.fanoMinorFreeInternal d F hF0 hFi hFk with hReg|hDual
  · rcases sey.regularInternal d F hF0 hFi hReg with hGr|hCo|hR
    · exact ⟨F,hF,hF0,hGr,hFb⟩
    · exact False.elim (hFb (good_mono hC (nv d F hF0 hCo)))
    · exact False.elim (hFb (by rw [sey.r10NoTriangles d F hF0 hR]; exact good_of_empty _))
  · exact False.elim (hFb (by rw [sey.fanoDualNoTriangles d F hF0 hDual]; exact good_of_empty _))

theorem tuza_equivalence {FanoFree Regular Graphic Cographic FanoDual R10 : Class}
    (sey : SeymourLeaves FanoFree Regular Graphic Cographic FanoDual R10)
    (nv : Universal Cographic 2) {C : ℝ} (hC : 2 ≤ C) :
    (Universal Graphic C ↔ Universal Regular C) ∧
      (Universal Regular C ↔ Universal FanoFree C) := by
  have restriction : Universal Graphic C → Universal FanoFree C := by
    intro hGr d E h0 hE
    by_contra! hbad
    obtain ⟨F,_,hF0,hFg,hFb⟩ := graphic_counterexample_restriction sey nv hC h0 hE hbad
    exact hFb (hGr d F hF0 hFg)
  have fr : Universal FanoFree C → Universal Regular C :=
    fun h d E h0 he => h d E h0 (sey.regularFanoMinorFree d E h0 he)
  have rg : Universal Regular C → Universal Graphic C :=
    fun h d E h0 he => h d E h0 (sey.graphicRegular d E h0 he)
  exact ⟨⟨fr ∘ restriction,rg⟩,⟨restriction ∘ rg,fr⟩⟩

#print axioms counterexample_core
#print axioms graphic_counterexample_restriction
#print axioms tuza_equivalence


lemma full_cover {d : ℕ} (E : Finset (BV d)) : covers E (triangles E) := by
  intro e he hd
  have hp : e.Nonempty := card_pos.mp (by rw [(tri_mem.mp he).2.1]; decide)
  obtain ⟨x,hx⟩ := hp
  exact disjoint_left.mp hd ((tri_mem.mp he).1 hx) hx

noncomputable def tau {d : ℕ} (E : Finset (BV d)) : ℕ := by
  classical
  exact ((E.powerset.filter (covers · (triangles E))).image card).min'
    ⟨E.card,mem_image.mpr ⟨E, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),full_cover _⟩,rfl⟩⟩

lemma tau_attain {d : ℕ} (E : Finset (BV d)) :
    ∃ a, a ⊆ E ∧ covers a (triangles E) ∧ a.card = tau E := by
  classical
  have ht := min'_mem ((E.powerset.filter (covers · (triangles E))).image card)
    ⟨E.card,mem_image.mpr ⟨E, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),full_cover _⟩,rfl⟩⟩
  obtain ⟨a,ha,hac⟩ := mem_image.mp ht
  exact ⟨a,mem_powerset.mp (mem_filter.mp ha).1,(mem_filter.mp ha).2,hac⟩

lemma tau_le_cover {d : ℕ} {E a : Finset (BV d)} (ha : covers a (triangles E)) : tau E ≤ a.card := by
  classical
  have hcap : covers (a ∩ E) (triangles E) := by
    intro e he hd
    obtain ⟨x,hxa,hxe⟩ := not_disjoint_iff.mp (ha e he)
    exact disjoint_left.mp hd (mem_inter.mpr ⟨hxa,(tri_mem.mp he).1 hxe⟩) hxe
  apply le_trans _ (card_le_card inter_subset_left : (a ∩ E).card ≤ a.card)
  unfold tau
  exact min'_le _ _ (mem_image.mpr ⟨a∩E,mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,hcap⟩,rfl⟩)

lemma good_iff_tau {d : ℕ} {E : Finset (BV d)} {C : ℝ} :
    good C (triangles E) ↔ (tau E : ℝ) ≤ C*n (triangles E) := by
  constructor
  · rintro ⟨a,ha,hc⟩
    exact le_trans (by exact_mod_cast tau_le_cover ha) hc
  · intro h
    obtain ⟨a,_,ha,he⟩ := tau_attain E
    exact ⟨a,ha,by simpa only [he] using h⟩

lemma n_pos_iff {d : ℕ} {E : Finset (BV d)} :
    0 < n (triangles E) ↔ (triangles E).Nonempty := by
  classical
  constructor
  · intro h
    obtain ⟨p,hp,hp'⟩ := attain (triangles E)
    exact (card_pos.mp (by omega : 0 < p.card)).mono hp.1
  · rintro ⟨e,he⟩
    have hp : packs {e} (triangles E) := by
      simp [packs,he,Set.PairwiseDisjoint, Set.Pairwise]
    have h := le_n hp
    simp only [card_singleton] at h
    omega

noncomputable def ratio {d : ℕ} (E : Finset (BV d)) : ℝ :=
  (tau E : ℝ)/n (triangles E)

lemma good_iff_ratio {d : ℕ} {E : Finset (BV d)} {C : ℝ} (hC : 0 ≤ C) :
    good C (triangles E) ↔ ratio E ≤ C := by
  by_cases hn : 0 < n (triangles E)
  · rw [good_iff_tau,ratio,div_le_iff₀ (by exact_mod_cast hn : (0:ℝ)<n (triangles E)),mul_comm]
  · have hn' : n (triangles E) = 0 := by omega
    have ht : triangles E = ∅ := not_nonempty_iff_eq_empty.mp (mt n_pos_iff.mpr hn)
    simp only [ratio,hn',Nat.cast_zero,div_zero]
    exact ⟨fun _ => hC, fun _ => ht ▸ good_of_empty _⟩

theorem pointwise_graphic_restriction
    {FanoFree Regular Graphic Cographic FanoDual R10 : Class}
    (sey : SeymourLeaves FanoFree Regular Graphic Cographic FanoDual R10)
    (nv : Universal Cographic 2) {d : ℕ} {E : Finset (BV d)}
    (h0 : 0 ∉ E) (hE : FanoFree d E) (hR : 2 < ratio E) :
    ∃ F ⊆ E, Graphic d F ∧ 0 < n (triangles F) ∧ ratio E ≤ ratio F := by
  classical
  let fs := (E.powerset.filter (Graphic d ·)).image ratio
  let s := insert 2 fs
  have hs : s.Nonempty := ⟨2, mem_insert_self _ _⟩
  let C := s.max' hs
  have hC : 2 ≤ C := le_max' _ _ (mem_insert_self _ _)
  have hCreal : 0 ≤ C := by linarith
  have hCR : ratio E ≤ C := by
    by_contra! hlt
    have hbad : ¬ good C (triangles E) := fun h => (not_le_of_gt hlt) ((good_iff_ratio hCreal).mp h)
    obtain ⟨F,hF,_,hg,hFb⟩ := graphic_counterexample_restriction sey nv hC h0 hE hbad
    apply hFb
    apply (good_iff_ratio hCreal).mpr
    exact le_max' _ _ (mem_insert_of_mem (mem_image.mpr ⟨F,mem_filter.mpr ⟨mem_powerset.mpr hF,hg⟩,rfl⟩))
  have hcS := max'_mem s hs
  rcases mem_insert.mp hcS with he | hm
  · linarith
  · obtain ⟨F,hf,hfR⟩ := mem_image.mp hm
    refine ⟨F,mem_powerset.mp (mem_filter.mp hf).1,(mem_filter.mp hf).2,?_,?_⟩
    · by_contra! hz
      have hzero : n (triangles F)=0 := by omega
      simp [ratio,hzero] at hfR
      linarith
    · rwa [hfR]

#print axioms pointwise_graphic_restriction


noncomputable abbrev Rank {d : ℕ} (X : Finset (BV d)) : ℕ := Module.finrank (ZMod 2) (Span X)

lemma rank_union {d : ℕ} (X Y : Finset (BV d)) :
    Rank X + Rank Y = Rank (X ∪ Y) +
      Module.finrank (ZMod 2) (Span X ⊓ Span Y : Submodule (ZMod 2) (BV d)) := by
  have hc : ((X ∪ Y : Finset (BV d)) : Set (BV d)) = (X : Set (BV d)) ∪ (Y : Set (BV d)) :=
    Finset.coe_union X Y
  have hs : Span (X ∪ Y) = Span X ⊔ Span Y :=
    (congrArg (Submodule.span (ZMod 2)) hc).trans (Submodule.span_union (X : Set (BV d)) (Y : Set (BV d)))
  have hf : Rank (X ∪ Y) = Module.finrank (ZMod 2) (Span X ⊔ Span Y : Submodule (ZMod 2) (BV d)) :=
    congrArg (fun W : Submodule (ZMod 2) (BV d) => Module.finrank (ZMod 2) W) hs
  rw [hf]
  exact (Submodule.finrank_sup_add_finrank_inf_eq (Span X) (Span Y)).symm

def HasFanoMinor {d : ℕ} (E : Finset (BV d)) : Prop :=
  ∃ (Q : Finset (BV d)) (f : BV 3 → BV d), Q ⊆ E ∧
    Set.InjOn f (((Finset.univ : Finset (BV 3)).erase 0 : Finset (BV 3)) : Set (BV 3)) ∧
    (∀ x ≠ 0, f x ∈ E \ Q) ∧
    ∀ T : Finset (BV 3), 0 ∉ T → Rank (Q ∪ T.image f) = Rank Q + Rank T

def FanoFree : Class := fun _ E => ¬ HasFanoMinor E

theorem fanoFree_restrict : RestrClosed FanoFree := by
  intro d E F hE hF
  rintro ⟨Q,f,hQ,hf,hmem,hRank⟩
  refine hE ⟨Q,f,hQ.trans hF,hf,?_,hRank⟩
  intro x hx
  exact mem_sdiff.mpr ⟨hF (mem_sdiff.mp (hmem x hx)).1,(mem_sdiff.mp (hmem x hx)).2⟩

def RepresentableOver {d : ℕ} (E : Finset (BV d)) (K : Type) [Field K] : Prop :=
  ∃ (m : ℕ) (f : BV d → (Fin m → K)),
    ∀ T : Finset (BV d), T ⊆ E →
      Rank T = Module.finrank K (Submodule.span K (f '' (T : Set (BV d))))

def Regular : Class := fun _ E => ∀ (K : Type) [Field K], RepresentableOver E K

def IsEdge {m : ℕ} (x : BV m) : Prop :=
  ((Finset.univ : Finset (Fin m)).filter (fun i => x i ≠ 0)).card = 2

def Graphic : Class := fun d E =>
  ∃ (m : ℕ) (f : BV d → BV m), (∀ x ∈ E, IsEdge (f x)) ∧
    ∀ T : Finset (BV d), T ⊆ E → Rank T = Rank (T.image f)

def Cographic : Class := fun d E =>
  ∃ (m : ℕ) (f : BV d → BV m),
    (∀ x ∈ E, f x = 0 ∨ IsEdge (f x)) ∧
    ∀ T : Finset (BV d), T ⊆ E →
     Rank T + Rank (E.image f) = T.card + Rank ((E \ T).image f)

def rankIso {d m : ℕ} (E : Finset (BV d)) (F : Finset (BV m)) : Prop :=
  ∃ f : BV d → BV m, Set.InjOn f (E : Set (BV d)) ∧ E.image f = F ∧
    ∀ T : Finset (BV d), T ⊆ E → Rank T = Rank (T.image f)

def fano : Finset (BV 3) := Finset.univ.erase 0
def rTen : Finset (BV 5) := Finset.univ.filter fun x =>
  ((Finset.univ : Finset (Fin 5)).filter (fun i => x i ≠ 0)).card = 3

def R10 : Class := fun _ E => rankIso E rTen

def FanoDual : Class := fun d E => ∃ f : BV d → BV 3,
    Set.InjOn f (E : Set (BV d)) ∧ E.image f = fano ∧
    ∀ T : Finset (BV d), T ⊆ E →
      Rank T + Rank fano = T.card + Rank (fano \ T.image f)

#print axioms fanoFree_restrict


lemma rank_pair_le {d : ℕ} (x y : BV d) : Rank ({x,y} : Finset (BV d)) ≤ 2 := by
  classical
  apply le_trans (finrank_span_finset_le_card ({x,y} : Finset (BV d)))
  exact card_le_two (a := x) (b := y)

lemma tri_rank {d : ℕ} {T : Finset (BV d)} (h0 : 0 ∉ T) (hc : T.card = 3) :
    (∑ x ∈ T, x = 0) ↔ Rank T ≤ 2 := by
  classical
  constructor
  · intro h
    obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp hc
    rw [sum_insert (by simp [hxy,hxz]),sum_insert (by simpa using hyz),sum_singleton] at h
    have hz : z = x+y := by
      apply add_left_cancel (a := x+y)
      rw [add_assoc,h,binary_twice]
    have hs : Span ({x,y,z} : Finset (BV d)) ≤ Span ({x,y} : Finset (BV d)) := by
      apply Submodule.span_le.mpr
      have hx : x ∈ Span ({x,y} : Finset (BV d)) := Submodule.subset_span (by simp)
      have hy : y ∈ Span ({x,y} : Finset (BV d)) := Submodule.subset_span (by simp)
      have hhz : z ∈ Span ({x,y} : Finset (BV d)) := hz ▸ (Span ({x,y} : Finset (BV d))).add_mem hx hy
      intro a ha
      change a ∈ ({x,y,z} : Finset (BV d)) at ha
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl|rfl|rfl <;> assumption
    exact (Submodule.finrank_mono hs).trans (rank_pair_le _ _)
  · intro h
    apply slice_triangle (Span T) _ h0 h hc
    intro x hx
    exact carrier_mem.mpr (Submodule.subset_span hx)

lemma bv3_rank_four {T : Finset (BV 3)} (h0 : 0 ∉ T) (h : 4 ≤ T.card) : Rank T = 3 := by
  classical
  have hs := small_slice (Span T) (S := T)
    (fun x hx => carrier_mem.mpr (Submodule.subset_span hx)) h0
  have hle : Rank T ≤ 3 := by
    have hp := Submodule.finrank_le (Span T)
    simpa using hp
  change T.card ≤ 2^(Rank T)-1 at hs
  by_contra! hne
  have hp : 2^(Rank T) ≤ 2^2 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

lemma fano_rank : Rank fano = 3 := by
  apply bv3_rank_four (by simp [fano])
  decide

theorem fanoDual_no_triangles {d : ℕ} {E : Finset (BV d)} (h0 : 0 ∉ E)
    (hE : FanoDual d E) : triangles E = ∅ := by
  classical
  obtain ⟨f,hf,heq,hr⟩ := hE
  apply eq_empty_iff_forall_notMem.mpr
  intro T hT
  obtain ⟨hsub,hc,hs⟩ := tri_mem.mp hT
  have hD := hr T hsub
  have him : T.image f ⊆ fano := heq ▸ Finset.image_subset_image hsub
  have hCard : (fano \ T.image f).card = 4 := by
    rw [card_sdiff_of_subset him,card_image_of_injOn (hf.mono hsub),hc]
    decide
  have hN : 0 ∉ fano \ T.image f := by simp [fano]
  have hRank := bv3_rank_four hN (by omega : 4 ≤ (fano \ T.image f).card)
  have htri := (tri_rank (fun hz => h0 (hsub hz)) hc).mp hs
  rw [fano_rank,hRank,hc] at hD
  omega

lemma binary_odd_weight {d : ℕ} {x : BV d}
    (h : ((Finset.univ : Finset (Fin d)).filter (fun i => x i ≠ 0)).card = 3) :
    ∑ i, x i = 1 := by
  classical
  rw [← Finset.sum_filter_ne_zero]
  calc
    _ = ∑ i ∈ (Finset.univ : Finset (Fin d)).filter (fun i => x i ≠ 0), (1 : ZMod 2) := by
      apply sum_congr rfl
      intro i hi
      have hn := (mem_filter.mp hi).2
      have all : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
      exact all _ hn
    _ = 1 := by simp [h,show (3 : ZMod 2)=1 by decide]

theorem rTen_no_triangles {d : ℕ} {E : Finset (BV d)} (h0 : 0 ∉ E)
    (hE : R10 d E) : triangles E = ∅ := by
  classical
  obtain ⟨f,hf,heq,hr⟩ := hE
  apply eq_empty_iff_forall_notMem.mpr
  intro T hT
  obtain ⟨hsub,hc,hs⟩ := tri_mem.mp hT
  have him : T.image f ⊆ rTen := heq ▸ Finset.image_subset_image hsub
  have hRank := (tri_rank (fun hz => h0 (hsub hz)) hc).mp hs
  rw [hr T hsub] at hRank
  have hh0 : 0 ∉ T.image f := by
    intro h0'
    have he := him h0'
    simp [rTen] at he
  have hci : (T.image f).card = 3 := by rw [card_image_of_injOn (hf.mono hsub),hc]
  have hzi := (tri_rank hh0 hci).mpr hRank
  obtain ⟨x,y,z,hxy,hxz,hyz,he⟩ := card_eq_three.mp hci
  have hx : x ∈ rTen := him (he ▸ by simp)
  have hy : y ∈ rTen := him (he ▸ by simp)
  have hz : z ∈ rTen := him (he ▸ by simp)
  rw [he,sum_insert (by simp [hxy,hxz]),sum_insert (by simpa using hyz),sum_singleton] at hzi
  have hp := congrArg (fun p : BV 5 => ∑ i, p i) hzi
  change (∑ i, (x i+(y i+z i))) = (∑ i : Fin 5, (0 : ZMod 2)) at hp
  simp only [sum_add_distrib,sum_const_zero] at hp
  rw [binary_odd_weight (mem_filter.mp hx).2,binary_odd_weight (mem_filter.mp hy).2,
      binary_odd_weight (mem_filter.mp hz).2] at hp
  exact (show (1 : ZMod 2)+(1+1) ≠ 0 by decide) hp

structure PublishedClassification : Prop where
  graphicRegular : ∀ d E, 0 ∉ E → Graphic d E → Regular d E
  regularFanoMinorFree : ∀ d E, 0 ∉ E → Regular d E → FanoFree d E
  seymour1981 : ∀ d E, 0 ∉ E → Internal4 E → FanoFree d E →
    Regular d E ∨ FanoDual d E
  seymour1980 : ∀ d E, 0 ∉ E → Internal4 E → Regular d E →
    Graphic d E ∨ Cographic d E ∨ R10 d E

theorem standardLeaves (sem : PublishedClassification) :
    SeymourLeaves FanoFree Regular Graphic Cographic FanoDual R10 where
  fanoMinorFreeRestriction := fanoFree_restrict
  graphicRegular := sem.graphicRegular
  regularFanoMinorFree := sem.regularFanoMinorFree
  fanoMinorFreeInternal := sem.seymour1981
  regularInternal := sem.seymour1980
  fanoDualNoTriangles := fun _ _ => fanoDual_no_triangles
  r10NoTriangles := fun _ _ => rTen_no_triangles

theorem classical_tuza_represented (sem : PublishedClassification) (nv : Universal Cographic 2)
    (C : ℝ) (hC : 2 ≤ C) :
    (Universal Graphic C ↔ Universal Regular C) ∧
      (Universal Regular C ↔ Universal FanoFree C) :=
  tuza_equivalence (standardLeaves sem) nv hC

theorem classical_tuza_pointwise (sem : PublishedClassification) (nv : Universal Cographic 2)
    {d : ℕ} {E : Finset (BV d)} (h0 : 0 ∉ E) (hE : FanoFree d E) (hR : 2 < ratio E) :
    ∃ F ⊆ E, Graphic d F ∧ 0 < n (triangles F) ∧ ratio E ≤ ratio F :=
  pointwise_graphic_restriction (standardLeaves sem) nv h0 hE hR

#print axioms classical_tuza_represented
#print axioms classical_tuza_pointwise


lemma map_back {U V : Type} [DecidableEq U] [DecidableEq V] {E : Finset U}
    {f : U → V} {g : V → U} (hgf : ∀ x ∈ E, g (f x)=x) {T : Finset U}
    (hT : T ⊆ E) : (T.image f).image g = T := by
  rw [image_image]
  exact (image_congr (fun x hx => hgf x (hT hx))).trans image_id

lemma transferred_good {U V : Type} [DecidableEq U] [DecidableEq V]
    {E : Finset U} {h : H U} {f : U → V} (hf : Set.InjOn f (E : Set U))
    (hs : ∀ t ∈ h, t ⊆ E) [Nonempty U] {C : ℝ} (hC : 0 ≤ C)
    (goodImage : good C (h.image (fun t => t.image f))) : good C h := by
  classical
  let g := Function.invFunOn f (E : Set U)
  have hgf : ∀ x ∈ E, g (f x)=x := fun _ hx => hf.leftInvOn_invFunOn hx
  obtain ⟨a,ha,hca⟩ := goodImage
  have hback : ∀ t ∈ h, (t.image f).image g = t := fun t ht => map_back hgf (hs t ht)
  have hu : n (h.image (fun t => t.image f)) ≤ n h := by
    obtain ⟨p,hp,hpc⟩ := attain (h.image (fun t => t.image f))
    let q := p.image (fun t => t.image g)
    have hpq : packs q h := by
      refine ⟨?_,?_⟩
      · intro t ht
        obtain ⟨t',ht',rfl⟩ := mem_image.mp ht
        obtain ⟨u,hu,rfl⟩ := mem_image.mp (hp.1 ht')
        rwa [hback u hu]
      · intro x hx y hy hxy
        obtain ⟨s,hsp,rfl⟩ := mem_image.mp hx
        obtain ⟨t,htp,rfl⟩ := mem_image.mp hy
        have hst := hp.2 hsp htp (fun he => hxy (he ▸ rfl))
        obtain ⟨v,hvh,rfl⟩ := mem_image.mp (hp.1 hsp)
        obtain ⟨w,hwh,rfl⟩ := mem_image.mp (hp.1 htp)
        rw [hback v hvh,hback w hwh]
        change Disjoint (v.image f) (w.image f) at hst
        change Disjoint v w
        rw [disjoint_left] at hst ⊢
        intro a hav haw
        exact hst (mem_image_of_mem _ hav) (mem_image_of_mem _ haw)
    have he : q.card = p.card := by
      apply card_image_of_injOn
      intro s hs' t ht' hst
      obtain ⟨u,hu,rfl⟩ := mem_image.mp (hp.1 hs')
      obtain ⟨v,hv,rfl⟩ := mem_image.mp (hp.1 ht')
      change (u.image f).image g = (v.image f).image g at hst
      rw [hback u hu,hback v hv] at hst
      exact congrArg (Finset.image f) hst
    rw [← hpc,← he]
    exact le_n hpq
  refine ⟨a.image g,?_ ,?_⟩
  · intro t ht hd
    obtain ⟨x,hxa,hxt⟩ := not_disjoint_iff.mp (ha _ (mem_image_of_mem _ ht))
    obtain ⟨y,hyt,rfl⟩ := mem_image.mp hxt
    exact disjoint_left.mp hd (mem_image_of_mem g hxa) (by rwa [hgf y (hs t ht hyt)])
  · have hac : ((a.image g).card : ℝ) ≤ a.card := by exact_mod_cast card_image_le
    exact hac.trans (hca.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hu) hC))

lemma edge_ne_zero {d : ℕ} {x : BV d} (h : IsEdge x) : x ≠ 0 := by
  rintro rfl
  simp [IsEdge] at h

lemma rank_doubleton {d : ℕ} {x y : BV d} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    Rank ({x,y} : Finset (BV d)) = 2 := by
  have hl := rank_pair_le x y
  apply le_antisymm hl
  by_contra! h
  have hs := small_slice (Span ({x,y} : Finset (BV d))) (S := {x,y})
    (fun z hz => carrier_mem.mpr (Submodule.subset_span hz)) (by simp [Ne.symm hx,Ne.symm hy])
  have hp : 2^(Rank ({x,y} : Finset (BV d))) ≤ 2^1 := Nat.pow_le_pow_right (by decide) (by omega)
  change ({x,y} : Finset (BV d)).card ≤ 2^(Rank ({x,y} : Finset (BV d)))-1 at hs
  rw [card_insert_of_notMem (by simpa using hxy),card_singleton] at hs
  omega

lemma graphic_rep_inj {d m : ℕ} {E : Finset (BV d)} (h0 : 0 ∉ E)
    {f : BV d → BV m} (hr : ∀ T ⊆ E, Rank T = Rank (T.image f)) :
    Set.InjOn f (E : Set (BV d)) := by
  intro x hx y hy he
  by_contra! hn
  have hsub : ({x,y} : Finset (BV d)) ⊆ E := insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩
  have h := hr {x,y} hsub
  rw [rank_doubleton (fun t => h0 (t ▸ hx)) (fun t => h0 (t ▸ hy)) hn,
    image_insert,image_singleton,he,insert_eq_of_mem (mem_singleton_self _)] at h
  have hc := finrank_span_finset_le_card (R := ZMod 2) ({f y} : Finset (BV m))
  have : Rank ({f y} : Finset (BV m)) ≤ 1 := by
    change Rank ({f y} : Finset (BV m)) ≤ ({f y} : Finset (BV m)).card at hc
    simpa only [card_singleton] using hc
  omega

lemma graphic_tri_map {d m : ℕ} {E : Finset (BV d)} {f : BV d → BV m} (h0 : 0 ∉ E)
    (hn : ∀ x ∈ E, f x ≠ 0)
    (hr : ∀ T ⊆ E, Rank T = Rank (T.image f)) :
    (triangles E).image (fun t => t.image f) = triangles (E.image f) := by
  classical
  have hi := graphic_rep_inj h0 hr
  have hzi : 0 ∉ E.image f := by
    intro h
    obtain ⟨x,hx,he⟩ := mem_image.mp h
    exact hn x hx he
  have back : ∀ {T : Finset (BV d)}, T ⊆ E → (T.image f ∈ triangles (E.image f) ↔ T ∈ triangles E) := by
    intro T hT
    have hiT : T.image f ⊆ E.image f := image_subset_image hT
    rw [tri_mem,tri_mem,card_image_of_injOn (hi.mono hT)]
    constructor
    · rintro ⟨_,hcard,hsum⟩
      have hd := (tri_rank (fun z => hzi (hiT z)) (by rwa [card_image_of_injOn (hi.mono hT)])).mp hsum
      rw [← hr T hT] at hd
      exact ⟨hT,hcard,(tri_rank (fun z => h0 (hT z)) hcard).mpr hd⟩
    · rintro ⟨_,hcard,hsum⟩
      have hd := (tri_rank (fun z => h0 (hT z)) hcard).mp hsum
      rw [hr T hT] at hd
      exact ⟨hiT,hcard,(tri_rank (fun z => hzi (hiT z)) (by rwa [card_image_of_injOn (hi.mono hT)])).mpr hd⟩
  ext t
  constructor
  · rintro ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    exact (back (tri_mem.mp hs).1).mpr hs
  · intro ht
    let T := E.filter (fun x => f x ∈ t)
    have hT : T ⊆ E := filter_subset _ _
    have heq : T.image f = t := by
      ext x
      rw [mem_image]
      exact ⟨fun ⟨z,hz,he⟩ => he ▸ (mem_filter.mp hz).2, fun hx =>
        let ⟨z,hz,he⟩ := mem_image.mp ((tri_mem.mp ht).1 hx)
        ⟨z,mem_filter.mpr ⟨hz,he.symm ▸ hx⟩,he⟩⟩
    exact mem_image.mpr ⟨T,(back hT).mp (heq ▸ ht),heq⟩

def GraphIncidenceBound (C : ℝ) : Prop :=
  ∀ d (E : Finset (BV d)), (∀ x ∈ E, IsEdge x) → good C (triangles E)

theorem graph_incidence_iff_graphic {C : ℝ} (hC : 0 ≤ C) :
    GraphIncidenceBound C ↔ Universal Graphic C := by
  constructor
  · intro h d E h0 hE
    obtain ⟨m,f,hf,hr⟩ := hE
    apply transferred_good (graphic_rep_inj h0 hr) (fun _ hz => (tri_mem.mp hz).1) hC
    rw [graphic_tri_map h0 (fun x hx => edge_ne_zero (hf x hx)) hr]
    exact h m _ (fun z hz => let ⟨x,hx,he⟩ := mem_image.mp hz; he ▸ hf x hx)
  · intro h d E hE
    exact h d E (fun h0 => edge_ne_zero (hE _ h0) rfl)
      ⟨d,id,hE,fun _ _ => by rw [image_id]⟩

theorem classical_tuza_incidence (sem : PublishedClassification) (nv : Universal Cographic 2)
    (C : ℝ) (hC : 2 ≤ C) :
    (GraphIncidenceBound C ↔ Universal Regular C) ∧
      (Universal Regular C ↔ Universal FanoFree C) := by
  have h := classical_tuza_represented sem nv C hC
  exact ⟨(graph_incidence_iff_graphic (by linarith)).trans h.1,h.2⟩

#print axioms classical_tuza_incidence


def edgeCol {d : ℕ} (a b : Fin d) : BV d := fun i => if i = a ∨ i = b then 1 else 0

lemma edgeCol_comm {d : ℕ} (a b : Fin d) : edgeCol a b = edgeCol b a := by
  funext i
  simp [edgeCol,or_comm]

lemma edgeCol_zero_at {d : ℕ} {a b i : Fin d} : edgeCol a b i = 0 ↔ i ≠ a ∧ i ≠ b := by
  simp [edgeCol]

lemma edgeCol_ne_zero {d : ℕ} (a b : Fin d) : edgeCol a b ≠ 0 := by
  intro h
  have hi := congrFun h a
  simp [edgeCol] at hi

lemma edgeCol_support {d : ℕ} (a b : Fin d) :
    Finset.univ.filter (fun i => edgeCol a b i ≠ 0) = {a,b} := by
  ext i
  by_cases ha : i = a <;> by_cases hb : i = b <;> simp [edgeCol,ha,hb]

lemma edgeCol_isEdge {d : ℕ} {a b : Fin d} (h : a ≠ b) : IsEdge (edgeCol a b) := by
  unfold IsEdge
  rw [edgeCol_support,card_insert_of_notMem (by simpa using h),card_singleton]

lemma edge_exists {d : ℕ} {x : BV d} (hx : IsEdge x) :
    ∃ a b : Fin d, a ≠ b ∧ x = edgeCol a b := by
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp hx
  refine ⟨a,b,hab,?_⟩
  funext i
  have hh : x i ≠ 0 ↔ i = a ∨ i = b := by
    have := congrArg (fun s : Finset (Fin d) => i ∈ s) he
    simpa using this
  rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) (x i) with h|h
  · have h' := mt hh.mpr (not_not.mpr h)
    simp [edgeCol,h,h']
  · have h' := hh.mp (by simp [h])
    simp [edgeCol,h,h']

lemma edge_sum_shared {d : ℕ} {a b c : Fin d}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    edgeCol a b + edgeCol a c = edgeCol b c := by
  funext i
  change edgeCol a b i + edgeCol a c i = edgeCol b c i
  by_cases hia : i = a
  · subst i
    have h : (1 : ZMod 2)+1=0 := by decide
    simp [edgeCol,hab,hac,h]
  · by_cases hib : i = b
    · subst i
      simp [edgeCol,Ne.symm hab,hbc]
    · by_cases hic : i = c
      · subst i
        simp [edgeCol,Ne.symm hac,Ne.symm hbc]
      · simp [edgeCol,hia,hib,hic]

lemma edge_triple_is_cycle {d : ℕ} {x y z : BV d} (hx : IsEdge x) (hy : IsEdge y)
    (hz : IsEdge z) (hxy : x ≠ y) (hyz : y ≠ z) (hs : x + (y+z)=0) :
    ∃ a b c : Fin d, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      x = edgeCol a b ∧ y = edgeCol a c ∧ z = edgeCol b c := by
  classical
  obtain ⟨a,b,hab,rfl⟩ := edge_exists hx
  obtain ⟨p,q,hpq,rfl⟩ := edge_exists hy
  have hzsum : z = edgeCol a b + edgeCol p q := by
    have hz0 : edgeCol a b + edgeCol p q + z = 0 := by simpa [add_assoc] using hs
    apply add_left_cancel (a := edgeCol a b + edgeCol p q)
    exact hz0.trans (binary_twice _).symm
  have hshare : a = p ∨ a = q ∨ b = p ∨ b = q := by
    by_contra! hn
    obtain ⟨hanp,hanq,hbnp,hbnq⟩ := hn
    let Y := Finset.univ.filter (fun i => edgeCol p q i ≠ 0)
    let Z := Finset.univ.filter (fun i => z i ≠ 0)
    have hyZ : Y ⊆ Z := by
      intro u hu
      have hu' : u = p ∨ u = q := by simpa only [Y,edgeCol_support,mem_insert,mem_singleton] using hu
      have ha0 : edgeCol a b u = 0 := by
        apply edgeCol_zero_at.mpr
        rcases hu' with rfl|rfl <;> exact ⟨Ne.symm (by assumption),Ne.symm (by assumption)⟩
      change u ∈ Finset.univ.filter (fun i => z i ≠ 0)
      have hY : edgeCol p q u ≠ 0 := (mem_filter.mp hu).2
      exact mem_filter.mpr ⟨mem_univ _,by rw [hzsum]; change edgeCol a b u + edgeCol p q u ≠ 0; simpa [ha0] using hY⟩
    have heq : Y = Z := eq_of_subset_of_card_le hyZ (by exact le_of_eq (hz.trans hy.symm))
    have haZ : a ∈ Z := by
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rw [hzsum]
      change edgeCol a b a + edgeCol p q a ≠ 0
      simp [edgeCol,hanp,hanq]
    have haY : a ∈ Y := heq.symm ▸ haZ
    simp [Y,edgeCol_support,hanp,hanq] at haY
  have helper : ∀ (u v w : Fin d), u ≠ v → u ≠ w →
       edgeCol u v ≠ edgeCol u w → z = edgeCol u v + edgeCol u w →
       ∃ c, u ≠ c ∧ v ≠ c ∧ edgeCol u w = edgeCol u c ∧ z = edgeCol v c := by
    intro u v w huv huw hne he
    have hvw : v ≠ w := fun h => hne (h ▸ rfl)
    exact ⟨w,huw,hvw,rfl,he.trans (edge_sum_shared huv huw hvw)⟩
  rcases hshare with h|h|h|h
  · subst p
    obtain ⟨c,hac,hbc,hyc,hzc⟩ := helper a b q hab hpq hxy hzsum
    exact ⟨a,b,c,hab,hac,hbc,rfl,hyc,hzc⟩
  · subst q
    rw [edgeCol_comm p a] at hxy hzsum
    obtain ⟨c,hac,hbc,hyc,hzc⟩ := helper a b p hab hpq.symm hxy hzsum
    exact ⟨a,b,c,hab,hac,hbc,rfl,(edgeCol_comm p a).trans hyc,hzc⟩
  · subst p
    rw [edgeCol_comm a b] at hxy hzsum
    obtain ⟨c,hbc,hac,hyc,hzc⟩ := helper b a q hab.symm hpq hxy hzsum
    exact ⟨b,a,c,hab.symm,hbc,hac,edgeCol_comm a b,hyc,hzc⟩
  · subst q
    rw [edgeCol_comm a b,edgeCol_comm p b] at hxy hzsum
    obtain ⟨c,hbc,hac,hyc,hzc⟩ := helper b a p hab.symm hpq.symm hxy hzsum
    exact ⟨b,a,c,hab.symm,hbc,hac,edgeCol_comm a b,(edgeCol_comm p b).trans hyc,hzc⟩

def GraphTriangle {d : ℕ} (T : Finset (BV d)) : Prop :=
  ∃ a b c : Fin d, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    T = {edgeCol a b,edgeCol a c,edgeCol b c}

theorem incidence_triangle_iff {d : ℕ} {E T : Finset (BV d)}
    (hE : ∀ x ∈ E, IsEdge x) :
    T ∈ triangles E ↔ T ⊆ E ∧ GraphTriangle T := by
  classical
  constructor
  · intro he
    obtain ⟨hsub,hc,hs⟩ := tri_mem.mp he
    obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp hc
    rw [sum_insert (by simp [hxy,hxz]),sum_insert (by simpa using hyz),sum_singleton] at hs
    obtain ⟨a,b,c,hab,hac,hbc,hx,hy,hz⟩ := edge_triple_is_cycle
      (hE x (hsub (by simp))) (hE y (hsub (by simp))) (hE z (hsub (by simp))) hxy hyz hs
    exact ⟨hsub, a,b,c,hab,hac,hbc,by simp only [hx,hy,hz]⟩
  · rintro ⟨hsub,a,b,c,hab,hac,hbc,rfl⟩
    have diff : ∀ (u v w : Fin d), u ≠ v → u ≠ w → v ≠ w →
      edgeCol u v ≠ edgeCol u w := by
      intro u v w huv huw hvw h
      have hp := congrFun h v
      simp [edgeCol,Ne.symm huv,hvw] at hp
    have hxy := diff a b c hab hac hbc
    have hxz : edgeCol a b ≠ edgeCol b c := by
      rw [edgeCol_comm a b]
      exact diff b a c hab.symm hbc hac
    have hyz : edgeCol a c ≠ edgeCol b c := by
      rw [edgeCol_comm a c,edgeCol_comm b c]
      exact diff c a b hac.symm hbc.symm hab
    refine tri_mem.mpr ⟨hsub,card_eq_three.mpr ⟨_,_,_,hxy,hxz,hyz,rfl⟩,?_⟩
    rw [sum_insert (by simp [hxy,hxz]),sum_insert (by simpa using hyz),sum_singleton,
        ← add_assoc,edge_sum_shared hab hac hbc,binary_twice]

#print axioms incidence_triangle_iff


def incidence {d : ℕ} (e : Finset (Fin d)) : BV d := fun v => if v ∈ e then 1 else 0

def supportEdges {d : ℕ} (x : BV d) : Finset (Fin d) := Finset.univ.filter (fun i => x i ≠ 0)

lemma incidence_left_inv {d : ℕ} (e : Finset (Fin d)) :
    supportEdges (incidence e) = e := by
  ext i
  simp [supportEdges,incidence]

lemma incidence_right_inv {d : ℕ} (x : BV d) :
    incidence (supportEdges x) = x := by
  funext i
  rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) (x i) with h|h <;>
    simp [incidence,supportEdges,h]

lemma incidence_pair {d : ℕ} (a b : Fin d) : incidence {a,b} = edgeCol a b := by
  funext i
  simp [incidence,edgeCol]

def OrdinaryTriangles {d : ℕ} (G : Finset (Finset (Fin d))) : H (Finset (Fin d)) := by
  classical
  exact G.powerset.filter (fun T => ∃ a b c : Fin d, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    T = {{a,b},{a,c},{b,c}})

lemma ordinary_mem {d : ℕ} {G T : Finset (Finset (Fin d))} :
    T ∈ OrdinaryTriangles G ↔ T ⊆ G ∧
      ∃ a b c : Fin d, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ T = {{a,b},{a,c},{b,c}} := by
  classical simp [OrdinaryTriangles]

lemma ordinary_map {d : ℕ} {G : Finset (Finset (Fin d))} (hg : ∀ e ∈ G, e.card = 2) :
    (OrdinaryTriangles G).image (fun T => T.image incidence) = triangles (G.image incidence) := by
  classical
  have hed : ∀ x ∈ G.image incidence, IsEdge x := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    change (supportEdges (incidence e)).card = 2
    rw [incidence_left_inv]
    exact hg e he
  ext T
  constructor
  · intro ht
    obtain ⟨S,hS,rfl⟩ := mem_image.mp ht
    obtain ⟨hsub,a,b,c,hab,hac,hbc,rfl⟩ := ordinary_mem.mp hS
    refine (incidence_triangle_iff hed).mpr ⟨image_subset_image hsub, a,b,c,hab,hac,hbc,?_⟩
    simp [incidence_pair]
  · intro ht
    obtain ⟨hsub,a,b,c,hab,hac,hbc,rfl⟩ := (incidence_triangle_iff hed).mp ht
    let S : Finset (Finset (Fin d)) := {{a,b},{a,c},{b,c}}
    have hSI : S.image incidence = {edgeCol a b,edgeCol a c,edgeCol b c} := by
      simp [S,incidence_pair]
    have hSG : S ⊆ G := by
      intro e he
      have hh := hsub (hSI ▸ mem_image_of_mem incidence he)
      obtain ⟨q,hq,heq⟩ := mem_image.mp hh
      have hqe : q=e := by
        simpa only [incidence_left_inv] using congrArg supportEdges heq
      exact hqe ▸ hq
    exact mem_image.mpr ⟨S,ordinary_mem.mpr ⟨hSG,a,b,c,hab,hac,hbc,rfl⟩,hSI⟩

def GraphBound (C : ℝ) : Prop :=
  ∀ d (G : Finset (Finset (Fin d))), (∀ e ∈ G, e.card = 2) → good C (OrdinaryTriangles G)

theorem ordinary_graph_incidence {C : ℝ} (hC : 0 ≤ C) :
    GraphBound C ↔ GraphIncidenceBound C := by
  constructor
  · intro h d E hE
    let G := E.image supportEdges
    have hg : ∀ e ∈ G, e.card = 2 := by
      intro e he
      obtain ⟨x,hx,rfl⟩ := mem_image.mp he
      exact hE x hx
    have gback : G.image incidence = E := by
      rw [image_image]
      exact (image_congr (fun x _ => incidence_right_inv x)).trans image_id
    have EqH : (triangles E).image (fun T => T.image supportEdges) = OrdinaryTriangles G := by
      have hforward : (OrdinaryTriangles G).image (fun T => T.image incidence) = triangles E := by
        rw [ordinary_map hg,gback]
      rw [← hforward,image_image]
      refine (image_congr (fun T _ => ?_)).trans image_id
      exact map_back (fun x _ => incidence_left_inv x) (Subset.refl _)
    apply transferred_good (E := E) (f := supportEdges)
      (fun x _ y _ he => by simpa only [incidence_right_inv] using congrArg incidence he)
      (fun _ hz => (tri_mem.mp hz).1) hC
    rw [EqH]
    exact h d G hg
  · intro h d G hg
    apply transferred_good
      (E := G) (f := incidence)
      (fun x _ y _ he => by simpa only [incidence_left_inv] using congrArg supportEdges he)
      (fun _ hz => (ordinary_mem.mp hz).1) hC
    rw [ordinary_map hg]
    apply h d
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    change (supportEdges (incidence e)).card = 2
    rw [incidence_left_inv]
    exact hg _ he

theorem classical_tuza (sem : PublishedClassification) (nv : Universal Cographic 2)
    (C : ℝ) (hC : 2 ≤ C) :
    (GraphBound C ↔ Universal Regular C) ∧
      (Universal Regular C ↔ Universal FanoFree C) := by
  have h := classical_tuza_incidence sem nv C hC
  exact ⟨(ordinary_graph_incidence (by linarith)).trans h.1,h.2⟩

#print axioms classical_tuza


/-- Ordinary simple graph on labelled vertices, with no loops or parallel edges. -/
structure LabelledSimple (d : ℕ) where
  adj : Fin d → Fin d → Prop
  symmetric : ∀ x y, adj x y → adj y x
  loopless : ∀ x, ¬ adj x x

def graphOfEdges {d : ℕ} (G : Finset (Finset (Fin d))) (hG : ∀ e ∈ G, e.card = 2) :
    LabelledSimple d where
  adj x y := ({x,y} : Finset (Fin d)) ∈ G
  symmetric x y h := by simpa only [pair_comm y x] using h
  loopless x h := by simpa using hG {x,x} h

noncomputable def edgesOfGraph {d : ℕ} (g : LabelledSimple d) : Finset (Finset (Fin d)) := by
  classical
  exact Finset.univ.filter (fun e => ∃ x y : Fin d, x ≠ y ∧ g.adj x y ∧ e = {x,y})

lemma edges_card_two {d : ℕ} (g : LabelledSimple d) :
    ∀ e ∈ edgesOfGraph g, e.card = 2 := by
  classical
  intro e h
  obtain ⟨x,y,hxy,_,rfl⟩ := (mem_filter.mp h).2
  exact card_eq_two.mpr ⟨x,y,hxy,rfl⟩

lemma edges_adj_iff {d : ℕ} (g : LabelledSimple d) (x y : Fin d) :
    ({x,y} : Finset (Fin d)) ∈ edgesOfGraph g ↔ g.adj x y := by
  classical
  constructor
  · intro h
    obtain ⟨a,b,hab,hadj,heq⟩ := (mem_filter.mp h).2
    have hx : x = a ∨ x = b := by
      have : x ∈ ({a,b} : Finset (Fin d)) := heq ▸ (by simp)
      simpa using this
    have hy : y = a ∨ y = b := by
      have : y ∈ ({a,b} : Finset (Fin d)) := heq ▸ (by simp)
      simpa using this
    have hxy : x ≠ y := by
      intro hh
      have hh2 := edges_card_two g _ h
      simp [hh] at hh2
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact (hxy rfl).elim
    · exact hadj
    · exact g.symmetric _ _ hadj
    · exact (hxy rfl).elim
  · intro h
    exact mem_filter.mpr ⟨mem_univ _, x,y,fun he => g.loopless x (he.symm ▸ h),h,rfl⟩

lemma edges_graph_inv {d : ℕ} (G : Finset (Finset (Fin d))) (hG : ∀ e ∈ G, e.card = 2) :
    edgesOfGraph (graphOfEdges G hG) = G := by
  classical
  ext e
  constructor
  · intro h
    obtain ⟨x,y,_,hadj,rfl⟩ := (mem_filter.mp h).2
    exact hadj
  · intro h
    obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp (hG e h)
    exact (edges_adj_iff (graphOfEdges G hG) x y).mpr h

theorem graph_bound_iff_adjacency (C : ℝ) :
    GraphBound C ↔ ∀ d (g : LabelledSimple d), good C (OrdinaryTriangles (edgesOfGraph g)) := by
  constructor
  · intro h d g
    exact h d _ (edges_card_two g)
  · intro h d G hG
    have hx := h d (graphOfEdges G hG)
    rwa [edges_graph_inv G hG] at hx

lemma exact_triangle_on_adjacency {d : ℕ} (g : LabelledSimple d) (T : Finset (Finset (Fin d))) :
    T ∈ OrdinaryTriangles (edgesOfGraph g) ↔ ∃ a b c : Fin d,
      g.adj a b ∧ g.adj a c ∧ g.adj b c ∧ T = {{a,b},{a,c},{b,c}} := by
  rw [ordinary_mem]
  constructor
  · rintro ⟨h,a,b,c,_,_,_,rfl⟩
    exact ⟨a,b,c,(edges_adj_iff g a b).mp (h (by simp)),(edges_adj_iff g a c).mp (h (by simp)),
      (edges_adj_iff g b c).mp (h (by simp)),rfl⟩
  · rintro ⟨a,b,c,hab,hac,hbc,rfl⟩
    have neq : ∀ x y, g.adj x y → x ≠ y := fun x _ h e => g.loopless x (e.symm ▸ h)
    refine ⟨?_,a,b,c,neq _ _ hab,neq _ _ hac,neq _ _ hbc,rfl⟩
    exact insert_subset_iff.mpr ⟨(edges_adj_iff g a b).mpr hab,
      insert_subset_iff.mpr ⟨(edges_adj_iff g a c).mpr hac,
        singleton_subset_iff.mpr ((edges_adj_iff g b c).mpr hbc)⟩⟩

theorem classical_tuza_adjacency (sem : PublishedClassification) (nv : Universal Cographic 2)
    (C : ℝ) (hC : 2 ≤ C) :
    ((∀ d (g : LabelledSimple d), good C (OrdinaryTriangles (edgesOfGraph g))) ↔ Universal Regular C) ∧
      (Universal Regular C ↔ Universal FanoFree C) := by
  have h := classical_tuza sem nv C hC
  exact ⟨(graph_bound_iff_adjacency C).symm.trans h.1,h.2⟩

#print axioms classical_tuza_adjacency


def completeFour : Finset (Finset (Fin 4)) := Finset.univ.filter (fun e => e.card=2)
def ordinaryTriple (a b c : Fin 4) : Finset (Finset (Fin 4)) :=
  {{a,b},{a,c},{b,c}}
def completeFourTriangles : H (Finset (Fin 4)) :=
  {ordinaryTriple 0 1 2, ordinaryTriple 0 1 3, ordinaryTriple 0 2 3, ordinaryTriple 1 2 3}

lemma completeFour_mem_ordinary (a b c : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ordinaryTriple a b c ∈ OrdinaryTriangles completeFour := by
  refine ordinary_mem.mpr ⟨?_,a,b,c,hab,hac,hbc,rfl⟩
  have hpair : ∀ x y : Fin 4, x ≠ y → ({x,y} : Finset (Fin 4)) ∈ completeFour := by
    intro x y hxy
    exact mem_filter.mpr ⟨mem_univ _,card_eq_two.mpr ⟨x,y,hxy,rfl⟩⟩
  exact insert_subset_iff.mpr ⟨hpair _ _ hab,
    insert_subset_iff.mpr ⟨hpair _ _ hac,singleton_subset_iff.mpr (hpair _ _ hbc)⟩⟩

lemma completeFour_triangle_list : OrdinaryTriangles completeFour = completeFourTriangles := by
  ext T
  constructor
  · intro ht
    obtain ⟨_,a,b,c,hab,hac,hbc,rfl⟩ := ordinary_mem.mp ht
    exact (show ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      ordinaryTriple a b c ∈ completeFourTriangles by decide) a b c hab hac hbc
  · intro ht
    simp only [completeFourTriangles,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl <;> exact completeFour_mem_ordinary _ _ _ (by decide) (by decide) (by decide)

lemma completeFour_pack_one : n (OrdinaryTriangles completeFour) ≤ 1 := by
  rw [completeFour_triangle_list]
  obtain ⟨p,hp,he⟩ := attain completeFourTriangles
  rw [← he]
  by_contra! h
  obtain ⟨s,t,hs,ht,hst⟩ := one_lt_card_iff.mp h
  have hdis : Disjoint s t := hp.2 hs ht hst
  have hg : ∀ s t : completeFourTriangles, ¬ Disjoint s.val t.val := by decide
  exact hg ⟨s,hp.1 hs⟩ ⟨t,hp.1 ht⟩ hdis

lemma completeFour_cover_two {a : Finset (Finset (Fin 4))}
    (ha : covers a (OrdinaryTriangles completeFour)) : 2 ≤ a.card := by
  rw [completeFour_triangle_list] at ha
  by_contra! h
  have one : a.card = 0 ∨ a.card = 1 := by omega
  rcases one with hzero|hone
  · rw [card_eq_zero.mp hzero] at ha
    exact ha (ordinaryTriple 0 1 2) (by simp [completeFourTriangles]) (by simp)
  · obtain ⟨e,rfl⟩ := card_eq_one.mp hone
    have hfind : ∀ e : Finset (Fin 4), ∃ t : completeFourTriangles, Disjoint ({e} : Finset (Finset (Fin 4))) t.val := by decide
    obtain ⟨⟨t,ht⟩,hf⟩ := hfind e
    exact ha t ht hf

theorem graph_bound_at_least_two {C : ℝ} (h : GraphBound C) : 2 ≤ C := by
  obtain ⟨a,ha,hc⟩ := h 4 completeFour (fun e he => (mem_filter.mp he).2)
  have ha2 : (2 : ℝ) ≤ a.card := by exact_mod_cast completeFour_cover_two ha
  have hn1 : (n (OrdinaryTriangles completeFour) : ℝ) ≤ 1 := by exact_mod_cast completeFour_pack_one
  have hpos : 0 ≤ C := by
    by_contra! ht
    have hn0 : (0:ℝ) ≤ n (OrdinaryTriangles completeFour) := by positivity
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hn1 hpos]

theorem all_tuza_constants_equal (sem : PublishedClassification) (nv : Universal Cographic 2) :
    ({C : ℝ | GraphBound C} = {C : ℝ | Universal Regular C}) ∧
      ({C : ℝ | Universal Regular C} = {C : ℝ | Universal FanoFree C}) := by
  have hin₁ : ∀ C : ℝ, Universal Regular C → GraphBound C := by
    intro C h
    by_cases hC : 0 ≤ C
    · exact (ordinary_graph_incidence hC).mpr ((graph_incidence_iff_graphic hC).mpr
        (fun d E h0 hG => h d E h0 (sem.graphicRegular d E h0 hG)))
    · have hn : 0 ≤ C := by
        have hg : Universal Graphic (0 : ℝ) := fun d E h0 he =>
          good_mono (le_of_not_ge hC) (h d E h0 (sem.graphicRegular d E h0 he))
        have hh := graph_bound_at_least_two ((ordinary_graph_incidence (by norm_num)).mpr
          ((graph_incidence_iff_graphic (by norm_num)).mpr hg))
        norm_num at hh
      contradiction
  have hin₂ : ∀ C : ℝ, Universal FanoFree C → Universal Regular C :=
    fun C h d E h0 he => h d E h0 (sem.regularFanoMinorFree d E h0 he)
  constructor
  · ext C
    change GraphBound C ↔ Universal Regular C
    exact ⟨fun h => (classical_tuza sem nv C (graph_bound_at_least_two h)).1.mp h, hin₁ C⟩
  · ext C
    change Universal Regular C ↔ Universal FanoFree C
    exact ⟨fun h => (classical_tuza sem nv C (graph_bound_at_least_two (hin₁ C h))).2.mp h,hin₂ C⟩

#print axioms all_tuza_constants_equal


theorem separation_rank_criterion {d : ℕ} {E : Finset (BV d)} :
    Sep E ↔ ∃ X Y : Finset (BV d), Disjoint X Y ∧ X ∪ Y = E ∧
      ((Rank X + Rank Y ≤ Rank E ∧ 1 ≤ X.card ∧ 1 ≤ Y.card) ∨
       (Rank X + Rank Y ≤ Rank E + 1 ∧ 2 ≤ X.card ∧ 2 ≤ Y.card) ∨
       (Rank X + Rank Y ≤ Rank E + 2 ∧ 4 ≤ X.card ∧ 4 ≤ Y.card)) := by
  constructor
  · rintro ⟨X,Y,hdis,rfl,hr,hx,hy⟩
    refine ⟨X,Y,hdis,rfl,?_⟩
    let r := Module.finrank (ZMod 2) (Span X ⊓ Span Y : Submodule (ZMod 2) (BV d))
    have hrEq : Rank X + Rank Y = Rank (X ∪ Y) + r := rank_union X Y
    change r ≤ 2 at hr
    change 2^r-1 < X.card at hx
    change 2^r-1 < Y.card at hy
    interval_cases r
    · left; omega
    · right; left; simp at hx hy; omega
    · right; right; simp at hx hy; omega
  · rintro ⟨X,Y,hdis,rfl,hsep⟩
    refine ⟨X,Y,hdis,rfl,?_⟩
    let r := Module.finrank (ZMod 2) (Span X ⊓ Span Y : Submodule (ZMod 2) (BV d))
    have hrEq : Rank X + Rank Y = Rank (X ∪ Y) + r := rank_union X Y
    change r ≤ 2 ∧ 2^r-1 < X.card ∧ 2^r-1 < Y.card
    have thresh (k : ℕ) (hk : r ≤ k) : 2^r-1 ≤ 2^k-1 :=
      Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) hk) 1
    rcases hsep with ⟨hRank,hX,hY⟩ | ⟨hRank,hX,hY⟩ | ⟨hRank,hX,hY⟩
    · have h := thresh 0 (by omega)
      exact ⟨by omega,by norm_num at h; omega,by norm_num at h; omega⟩
    · have h := thresh 1 (by omega)
      exact ⟨by omega,by norm_num at h; omega,by norm_num at h; omega⟩
    · have h := thresh 2 (by omega)
      exact ⟨by omega,by norm_num at h; omega,by norm_num at h; omega⟩

#print axioms separation_rank_criterion

end OSP.Tuza

namespace OSP.Tuza

/-- The broader Nomoto--van der Pol hypothesis forbids only restrictions. -/
def FanoRestrictionFree : Class := fun d E =>
  ¬ ∃ F ⊆ E, rankIso F ((Finset.univ : Finset (BV 3)).erase 0)

theorem fanoRestrictionFree_closed : RestrClosed FanoRestrictionFree := by
  intro d E F hE hF
  rintro ⟨T, hTF, hT⟩
  exact hE ⟨T, hTF.trans hF, hT⟩

theorem fano_restriction_internal4_iff {C : ℝ} (hC : 2 ≤ C) :
    Universal FanoRestrictionFree C ↔
      ∀ d (E : Finset (BV d)), 0 ∉ E → FanoRestrictionFree d E →
        Internal4 E → good C (triangles E) :=
  ⟨fun h d E h0 hE _ => h d E h0 hE,
    internal4_suffices fanoRestrictionFree_closed hC⟩

#print axioms fano_restriction_internal4_iff

end OSP.Tuza
