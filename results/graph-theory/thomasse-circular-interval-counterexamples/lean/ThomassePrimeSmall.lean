import ThomassePrimeLarge
namespace OSP.Thomasse
open Finset
open scoped Classical

theorem small_module_impossible (r : ℕ) (hr : 3≤r) (M : Finset (Vertex r))
    (hM : Homogeneous r M) (hm : 1<M.card) (hp : M≠univ) (hHalf : 2*M.card≤order r)
    (h0 : (0:Vertex r)∈M)
    (hmax : ∀ N : Finset (Vertex r), Homogeneous r N → 1<N.card → N≠univ → N.card≤M.card) :
    False := by
  classical
  have hzero : translate r M 0=M := by ext z; simp [translate_mem]
  have hShift (x : Vertex r) (hx : x∈M) : translate r M x=M := by
    by_contra hne
    have hIX : x∈translate r M x := by simpa [translate_mem] using h0
    have hI0 : x∈translate r M 0 := by simpa [hzero] using hx
    have hMne : translate r M x≠translate r M 0 := by rwa [hzero]
    have hunion := distinct_translates_unite r M hM hm hmax x 0 hMne ⟨x,hIX,hI0⟩
    have H := Finset.card_union_add_card_inter (s:=translate r M x) (t:=translate r M 0)
    have Hpos : 0<(translate r M x ∩ translate r M 0).card :=
      Finset.card_pos.mpr ⟨x,Finset.mem_inter.mpr ⟨hIX,hI0⟩⟩
    have hncard : (univ : Finset (Vertex r)).card=order r := by simp [Vertex]
    rw [hunion, hncard, translate_card,translate_card] at H
    omega
  have hNeg (x : Vertex r) (hx : x∈M) : -x∈M := by
    have H : (0:Vertex r)∈translate r M x := by rw [hShift x hx]; exact h0
    simpa [translate_mem] using H
  have hOne : (1:Vertex r)∉M := by
    intro h
    exact hp (translate_one_forces_univ r M h0 (hShift _ h))
  obtain ⟨x,hx,hxn⟩ : ∃ x∈M, x≠(0:Vertex r) := by
    by_contra! H
    have hh : M⊆({0}:Finset (Vertex r)) := fun z hz=>Finset.mem_singleton.mpr (H z hz)
    have h := Finset.card_le_card hh
    simp at h
    omega
  have hlt : x.val<order r := ZMod.val_lt _
  have hN (y : Vertex r) (hy : y≠0) : 0<y.val := by
    by_contra! H
    apply hy
    rw [←ZMod.natCast_zmod_val y, Nat.eq_zero_of_le_zero H,Nat.cast_zero]
  have hs : ∃ d∈M, d≠(0:Vertex r) ∧ 2*d.val≤order r := by
    by_cases H : 2*x.val≤order r
    · exact ⟨x,hx,hxn,H⟩
    · haveI : NeZero x := ⟨hxn⟩
      refine ⟨-x,hNeg x hx,neg_ne_zero.mpr hxn,?_⟩
      rw [ZMod.val_neg_of_ne_zero]
      omega
  obtain ⟨d,hd,hd0,hd2⟩ := hs
  let N := translate r M 1
  have hNmod := translate_homogeneous r M hM (1:Vertex r)
  have hZ : (0:Vertex r)∉N := by
    intro hx
    have H : -(1:Vertex r)∈M := by simpa [N,translate_mem] using hx
    exact hOne (by simpa using hNeg _ H)
  have h1 : (1:Vertex r)∈N := by simpa [N,translate_mem] using h0
  have he : (1-d:Vertex r)∈N := by
    have hE : (1-d:Vertex r)-1 = -d := by abel
    simpa [N,translate_mem,hE] using hNeg d hd
  have hA := (hNmod 0 hZ 1 h1 (1-d) he).1.mp (by simpa using unit_arc r hr (0:Vertex r))
  have hdn1 : d≠(1:Vertex r) := fun hh=>hOne (hh ▸ hd)
  have hD : 2≤d.val := by
    have hh := hN d hd0
    by_contra! H
    have he : d.val=1 := by omega
    apply hdn1
    rw [←ZMod.natCast_zmod_val d,he,Nat.cast_one]
  have hV : (1-d:Vertex r).val=order r-d.val+1 := by
    haveI : NeZero d := ⟨hd0⟩
    have h1 : (1:Vertex r).val=1 := by
      simpa using ZMod.val_natCast_of_lt (n:=order r) (a:=1) (by unfold order; omega)
    have hneg : (-d).val=order r-d.val := ZMod.val_neg_of_ne_zero d
    have hLt : (-d).val+(1:Vertex r).val<order r := by rw [hneg,h1]; omega
    rw [sub_eq_add_neg,add_comm,ZMod.val_add_of_lt hLt,hneg,h1]
  have hAV : step r (1-d:Vertex r).val := by simpa [arc] using hA
  rw [hV] at hAV
  have hS := (step_small hAV).2
  have ho : order r=3*r+2 := rfl
  omega

theorem prime (r : ℕ) (hr : 3≤r) :
    ∀ M : Finset (Vertex r), Homogeneous r M → 1<M.card → M=univ := by
  intro M hM hm
  by_contra hp
  obtain ⟨A,hA,ha,ha',hmax⟩ := proper_nontriv_max r ⟨M,hM,hm,hp⟩
  by_cases H : 2*A.card≤order r
  · have hP : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p,hpA⟩ := hP
    let B := translate r A (-p)
    have hcard : B.card=A.card := translate_card r A (-p)
    have hB := translate_homogeneous r A hA (-p)
    have h0 : (0:Vertex r)∈B := by simpa [B,translate_mem] using hpA
    have hB' : B≠univ := by
      intro h
      have hh : A.card < (univ : Finset (Vertex r)).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,ha'⟩)
      have hh' : A.card=(univ : Finset (Vertex r)).card := hcard.symm.trans (congrArg Finset.card h)
      rw [hh'] at hh
      exact (lt_irrefl _) hh
    exact small_module_impossible r hr B hB (by omega) hB' (by omega) h0
      (fun N hN hNn hNp => (hmax N hN hNn hNp).trans (by omega))
  · exact large_module_impossible r hr A hA ha ha' (by omega) hmax

#print axioms prime
end OSP.Thomasse
