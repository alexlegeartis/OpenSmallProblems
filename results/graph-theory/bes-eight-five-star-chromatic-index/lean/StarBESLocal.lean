import StarBESCore
namespace OSP.StarBES
noncomputable section
open Finset
open scoped Classical

theorem small_parts {a b c : ℕ} (hs : a+b+c≤8) (h₁ : 5≤a*b) (h₂ : 5≤a*c) (h₃ : 5≤b*c) :
    a≤3 ∧ b≤3 ∧ c≤3 ∧ (a≤2 ∨ b≤2 ∨ c≤2) := by
  have ha : 2≤a := by
    by_contra! h
    have H : a=0 ∨ a=1 := by omega
    rcases H with rfl|rfl <;> simp_all <;> omega
  have hb : 2≤b := by
    by_contra! h
    have H : b=0 ∨ b=1 := by omega
    rcases H with rfl|rfl <;> simp_all <;> omega
  have hc : 2≤c := by
    by_contra! h
    have H : c=0 ∨ c=1 := by omega
    rcases H with rfl|rfl <;> simp_all <;> omega
  refine ⟨?_,?_,?_,by omega⟩
  · by_contra! h
    have H : b=2 ∧ c=2 := by omega
    simp [H.1,H.2] at h₃
  · by_contra! h
    have H : a=2 ∧ c=2 := by omega
    simp [H.1,H.2] at h₂
  · by_contra! h
    have H : a=2 ∧ b=2 := by omega
    simp [H.1,H.2] at h₁

theorem support_cards {X Y Z : Type} (A : Finset (Trip X Y Z))
    (hL : LinearIn A.toList) :
    A.card ≤ (A.image Prod.fst).card*(A.image (fun p => p.2.1)).card ∧
    A.card ≤ (A.image Prod.fst).card*(A.image (fun p => p.2.2)).card ∧
    A.card ≤ (A.image (fun p => p.2.1)).card*(A.image (fun p => p.2.2)).card := by
  classical
  have helper {P Q : Type} (p : Trip X Y Z→P) (q : Trip X Y Z→Q)
      (h : Set.InjOn (fun x => (p x,q x)) (A : Set (Trip X Y Z))) :
      A.card ≤ (A.image p).card*(A.image q).card := by
    rw [← card_image_of_injOn h,← card_product]
    exact card_le_card (by
      intro v hv
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      exact mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hx⟩)
  refine ⟨helper _ _ ?_,helper _ _ ?_,helper _ _ ?_⟩ <;>
    intro a ha b hb he <;> by_contra hn
  · exact (hL a (mem_toList.mpr ha) b (mem_toList.mpr hb) hn).1
      ⟨congrArg (fun p : X×Y => p.1) he,congrArg (fun p : X×Y => p.2) he⟩
  · exact (hL a (mem_toList.mpr ha) b (mem_toList.mpr hb) hn).2.1
      ⟨congrArg (fun p : X×Z => p.1) he,congrArg (fun p : X×Z => p.2) he⟩
  · exact (hL a (mem_toList.mpr ha) b (mem_toList.mpr hb) hn).2.2
      ⟨congrArg (fun p : Y×Z => p.1) he,congrArg (fun p : Y×Z => p.2) he⟩

def embedSmall {X : Type} (F : Finset X) (h : F.card≤3) : F ↪ Fin 3 :=
  (Fintype.equivFin F).toEmbedding.trans
    (Fin.castLEEmb (show Fintype.card F≤3 by simpa using h))

theorem embedSmall_avoid {X : Type} (F : Finset X) (h : F.card≤3) (h' : F.card≤2) (x : F) :
    embedSmall F h x ≠ 2 := by
  intro hh
  have hv := (Fintype.equivFin F x).isLt
  have H : (Fintype.equivFin F x).val = 2 := congrArg Fin.val hh
  rw [H] at hv
  have hv' : 2 < F.card := by simpa using hv
  omega

theorem encUniverse_mem (dim : Fin 3) (p : T) : p ∈ encUniverse dim ↔
    (if dim=0 then p.1 else if dim=1 then p.2.1 else p.2.2) ≠ 2 := by
  rcases p with ⟨x,y,z⟩
  simp [encUniverse,List.mem_flatMap,List.mem_map]

theorem encUniverse_nodup (dim : Fin 3) : (encUniverse dim).Nodup := by fin_cases dim <;> decide

theorem local_contradiction {X Y Z : Type} (A : Finset (Trip X Y Z)) (hA : A.card=5)
    (hs : (A.image Prod.fst).card+(A.image (fun p => p.2.1)).card+(A.image (fun p => p.2.2)).card≤8)
    (hL : LinearIn A.toList) (hS : StarOn A.toList) : False := by
  classical
  let Xs := A.image Prod.fst
  let Ys := A.image (fun p => p.2.1)
  let Zs := A.image (fun p => p.2.2)
  obtain ⟨h₁,h₂,h₃⟩ := support_cards A hL
  rw [hA] at h₁ h₂ h₃
  obtain ⟨ha,hb,hc,hd⟩ := small_parts hs h₁ h₂ h₃
  let iX := embedSmall Xs ha
  let iY := embedSmall Ys hb
  let iZ := embedSmall Zs hc
  let f (v : A) : T := (iX ⟨v.val.1,mem_image_of_mem _ v.property⟩,
    iY ⟨v.val.2.1,mem_image_of_mem _ v.property⟩,iZ ⟨v.val.2.2,mem_image_of_mem _ v.property⟩)
  have hx (v w : A) : (f v).1=(f w).1 ↔ v.val.1=w.val.1 :=
    ⟨fun H => congrArg Subtype.val (iX.injective H),fun H => congrArg iX (Subtype.ext H)⟩
  have hy (v w : A) : (f v).2.1=(f w).2.1 ↔ v.val.2.1=w.val.2.1 :=
    ⟨fun H => congrArg Subtype.val (iY.injective H),fun H => congrArg iY (Subtype.ext H)⟩
  have hz (v w : A) : (f v).2.2=(f w).2.2 ↔ v.val.2.2=w.val.2.2 :=
    ⟨fun H => congrArg Subtype.val (iZ.injective H),fun H => congrArg iZ (Subtype.ext H)⟩
  have hf : Function.Injective f := by
    intro v w h
    exact Subtype.ext (Prod.ext ((hx _ _).mp (congrArg Prod.fst h))
      (Prod.ext ((hy _ _).mp (congrArg (fun p=>p.2.1) h)) ((hz _ _).mp (congrArg (fun p=>p.2.2) h))))
  let B := (univ : Finset A).map ⟨f,hf⟩
  have hB : B.card=5 := by simp [B,hA]
  have hdim : ∃ j : Fin 3, ∀ v : A, f v ∈ encUniverse j := by
    rcases hd with h|h|h
    · exact ⟨0,fun v => (encUniverse_mem _ _).mpr (by
        simp only [if_pos rfl]; exact embedSmall_avoid Xs ha h _)⟩
    · exact ⟨1,fun v => (encUniverse_mem _ _).mpr (by
        simp only [if_neg (show (1:Fin 3)≠0 by decide),if_pos rfl]
        exact embedSmall_avoid Ys hb h _)⟩
    · exact ⟨2,fun v => (encUniverse_mem _ _).mpr (by
        simp only [if_neg (show (2:Fin 3)≠0 by decide),if_neg (show (2:Fin 3)≠1 by decide)]
        exact embedSmall_avoid Zs hc h _)⟩
  obtain ⟨j,hj⟩ := hdim
  let M := (encUniverse j).filter (fun v => decide (v∈B))
  have hm (v : T) : v ∈ M ↔ v ∈ B := by
    simp only [M,List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
    intro hv
    obtain ⟨p,_,rfl⟩ := mem_map.mp hv
    exact hj p
  have hN : M.Nodup := (encUniverse_nodup j).filter _
  have hlen : M.length=5 := by
    rw [← List.toFinset_card_of_nodup hN,← hB]
    congr 1
    ext v
    simp [hm]
  have hmap (v : T) (hv : v∈M++[]) : ∃ p : A, f p = v := by
    obtain ⟨p,_,he⟩ := mem_map.mp ((hm v).mp (by simpa using hv))
    exact ⟨p,he⟩
  refine search_sound _ M [] 5 List.filter_sublist hlen ?_ ?_ (tested j)
  · intro a h_a b h_b hne
    obtain ⟨v,rfl⟩ := hmap a h_a
    obtain ⟨w,rfl⟩ := hmap b h_b
    have hne' : v.val≠w.val := fun h => hne (congrArg f (Subtype.ext h))
    simpa only [hx,hy,hz] using hL v.val (mem_toList.mpr v.property) w.val (mem_toList.mpr w.property) hne'
  · intro a h_a b h_b c h_c d h_d hAlt
    obtain ⟨v,rfl⟩ := hmap a h_a
    obtain ⟨w,rfl⟩ := hmap b h_b
    obtain ⟨y,rfl⟩ := hmap c h_c
    obtain ⟨z,rfl⟩ := hmap d h_d
    have hh (p q : A) : f p=f q ↔ p.val=q.val :=
      ⟨fun h => congrArg Subtype.val (hf h),fun h => congrArg f (Subtype.ext h)⟩
    apply hS v.val (mem_toList.mpr v.property) w.val (mem_toList.mpr w.property)
      y.val (mem_toList.mpr y.property) z.val (mem_toList.mpr z.property)
    simpa only [Alternating,ne_eq,hh,hx,hy,hz] using hAlt

#print axioms local_contradiction
end
end OSP.StarBES
