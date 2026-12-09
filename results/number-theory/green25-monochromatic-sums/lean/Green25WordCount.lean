import Green25NearBin

namespace OSP.Green25

noncomputable def wordEquiv (d B : ℕ) (hB : 0 < B) : (Fin d → Fin B) ≃ Fin (B^d) := by
  let f (a : Fin d → Fin B) : Fin (B^d) :=
    ⟨encodeDigits B (fun i => (a i : ℕ)), encodeDigits_lt B hB _ (fun i => (a i).isLt)⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b hab
    have he := encodeDigits_inj B hB _ _ (fun i => (a i).isLt) (fun i => (b i).isLt)
      (congrArg Fin.val hab)
    funext i
    exact Fin.ext (congrFun he i)
  · intro x
    obtain ⟨a,ha,he⟩ := encodeDigits_surj d B hB x.val x.isLt
    exact ⟨fun i => ⟨a i,ha i⟩,Fin.ext he⟩

noncomputable def wholeEquiv (H d B : ℕ) (hB : 0 < B) :
    (Fin H × (Fin d → Fin B)) ≃ Fin (H*(B^d)) :=
  ((Equiv.refl _).prodCongr (wordEquiv d B hB)).trans finProdFinEquiv

theorem digitsOf_wholeEquiv (H d B : ℕ) (hB : 0 < B) (p : Fin H × (Fin d → Fin B)) :
    digitsOf d B ((wholeEquiv H d B hB p : Fin (H*B^d)) : ℕ) =
      fun i => (p.2 i : ℕ) := by
  change digitsOf d B (encodeDigits B (fun i => (p.2 i : ℕ)) + B^d*(p.1 : ℕ)) = _
  exact digitsOf_encode_mixed B _ hB _ (fun i => (p.2 i).isLt)

theorem count_word_property (H d B : ℕ) (hB : 0 < B) (P : (Fin d → ℕ) → Prop)
    [DecidablePred P] :
    ((Finset.univ : Finset (Fin (H*B^d))).filter
        (fun x : Fin (H*B^d) => P (digitsOf d B x.val))).card =
      H * ((Finset.univ : Finset (Fin d → Fin B)).filter
        (fun f => P (fun i => (f i : ℕ)))).card := by
  classical
  let e := wholeEquiv H d B hB
  let T : Finset (Fin d → Fin B) := Finset.univ.filter (fun f => P (fun i => (f i : ℕ)))
  have he : ((Finset.univ : Finset (Fin (H*B^d))).filter (fun x : Fin (H*B^d) => P (digitsOf d B x.val))) =
      ((Finset.univ : Finset (Fin H)) ×ˢ T).image e := by
    ext x
    have hx := e.apply_symm_apply x
    constructor
    · intro h
      have hp := (Finset.mem_filter.mp h).2
      rw [← hx,digitsOf_wholeEquiv H d B hB] at hp
      exact Finset.mem_image.mpr ⟨e.symm x, Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩⟩,hx⟩
    · intro h
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        rw [digitsOf_wholeEquiv H d B hB]
        exact (Finset.mem_filter.mp (Finset.mem_product.mp hq).2).2⟩
  rw [he,Finset.card_image_of_injective _ e.injective,Finset.card_product,
    Finset.card_univ,Fintype.card_fin]

#print axioms count_word_property
end OSP.Green25
