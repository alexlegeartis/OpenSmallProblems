import ThomasseModules
namespace OSP.Thomasse
open Finset
open scoped Classical

theorem large_module_impossible (r : ℕ) (hr : 3≤r) (M : Finset (Vertex r))
    (hM : Homogeneous r M) (hm : 1<M.card) (hp : M≠univ) (hHalf : order r<2*M.card)
    (hmax : ∀ N : Finset (Vertex r), Homogeneous r N → 1<N.card → N≠univ → N.card≤M.card) :
    False := by
  classical
  obtain ⟨c,hc⟩ : ∃ c, c∉M := by
    by_contra! H
    exact hp (Finset.eq_univ_of_forall H)
  let A (x : Vertex r) := translate r M (x-c)
  let B (x : Vertex r) := (A x)ᶜ
  have hAcard (x : Vertex r) : (A x).card=M.card := translate_card _ _ _
  have hncard : (univ : Finset (Vertex r)).card=order r := by simp [Vertex]
  have hBcard (x : Vertex r) : (B x).card=order r-M.card := by
    dsimp [B]
    rw [Finset.card_compl,hAcard]
    exact congrArg (·-M.card) (by simpa using hncard)
  have hMle : M.card≤order r := by
    rw [←hncard]
    exact Finset.card_le_card (Finset.subset_univ _)
  have hxB (x : Vertex r) : x∈B x := by
    simp only [B,Finset.mem_compl,A,translate_mem,sub_sub_cancel]
    exact hc
  have hdis (x y : Vertex r) (hne : B x≠B y) : Disjoint (B x) (B y) := by
    have hAn : A x≠A y := fun h=>hne (congrArg (fun s : Finset (Vertex r) => sᶜ) h)
    have hI : ∃ z, z∈A x ∧ z∈A y := by
      by_contra! H
      have hd : Disjoint (A x) (A y) :=
        Finset.disjoint_left.mpr (fun z hz hz'=>H z hz hz')
      have hsum := Finset.card_union_of_disjoint hd
      rw [hAcard,hAcard] at hsum
      have H := (Finset.card_le_card (Finset.subset_univ (A x∪A y)))
      rw [hncard,hsum] at H
      omega
    have hh := distinct_translates_unite r M hM hm hmax (x-c) (y-c) hAn hI
    refine Finset.disjoint_left.mpr fun z hzx hzy=>?_
    have H : z∈A x∪A y := by rw [hh]; exact Finset.mem_univ _
    have Hx : z∉A x := Finset.mem_compl.mp hzx
    have Hy : z∉A y := Finset.mem_compl.mp hzy
    exact (Finset.mem_union.mp H).elim Hx Hy
  have arc_same_block (x y : Vertex r) (he : arc r x y) : B x=B y := by
    by_contra hne
    have hdisxy := hdis x y hne
    obtain ⟨z,hzx,hzy⟩ : ∃ z, z∉B x ∧ z∉B y := by
      by_contra! H
      have he : B x∪B y=univ := Finset.eq_univ_of_forall (by
        intro z
        by_cases hzx : z∈B x
        · exact Finset.mem_union_left _ hzx
        · exact Finset.mem_union_right _ (H z hzx))
      have hh := Finset.card_union_of_disjoint hdisxy
      rw [hBcard,hBcard,he,hncard] at hh
      omega
    have hyx : y∉B x := fun hyx=>Finset.disjoint_left.mp hdisxy hyx (hxB y)
    have hxz : x∉B z := by
      have hnx : B x≠B z := fun h=>hzx (h ▸ hxB z)
      exact fun h=>Finset.disjoint_left.mp (hdis x z hnx) (hxB x) h
    have hyz : y∉B z := by
      have hny : B y≠B z := fun h=>hzy (h ▸ hxB z)
      exact fun h=>Finset.disjoint_left.mp (hdis y z hny) (hxB y) h
    have AX (a b : Vertex r) (hab : a∉B b) : a∈A b := by
      simpa only [B,Finset.mem_compl,not_not] using hab
    have X : x∉A x := Finset.mem_compl.mp (hxB x)
    have Z : z∉A z := Finset.mem_compl.mp (hxB z)
    have Hx := translate_homogeneous r M hM (x-c) x X y (AX y x hyx) z (AX z x hzx)
    have Hz := translate_homogeneous r M hM (z-c) z Z x (AX x z hxz) y (AX y z hyz)
    -- At x, y and z are seen alike; at z, x and y are seen alike.
    have hxzA := Hx.1.mp he
    have hyzA := Hz.2.mp hxzA
    have hxy' : x∉B y := fun h=>Finset.disjoint_left.mp hdisxy (hxB x) h
    have Y : y∉A y := Finset.mem_compl.mp (hxB y)
    have Hy := translate_homogeneous r M hM (y-c) y Y x (AX x y hxy') z (AX z y hzy)
    have hzyA := Hy.2.mp he
    exact no_digon r hr y z ⟨hyzA,hzyA⟩
  have hcast (k : ℕ) : B (k:Vertex r)=B 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,←arc_same_block _ _ (unit_arc r hr (k:Vertex r)),ih]
  have hAll : B 0=univ := Finset.eq_univ_of_forall (by
    intro x
    have hh : B x=B 0 := by simpa only [ZMod.natCast_zmod_val] using hcast x.val
    exact hh ▸ hxB x)
  have hC := hBcard 0
  rw [hAll,hncard] at hC
  omega

#print axioms large_module_impossible
end OSP.Thomasse
