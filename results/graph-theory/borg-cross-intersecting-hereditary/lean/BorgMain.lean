import BorgOdds

namespace OSP.Borg
open scoped BigOperators
open Finset
noncomputable section
open Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem product_two (H A B : Finset (Finset ι)) (hH : Hereditary H)
    (hA : A ⊆ H) (hB : B ⊆ H) (hab : Cross A B) :
    (A.card:ℝ)*B.card ≤ (bestStar H:ℝ)^2 := by
  let N : ℝ := H.card
  let a : ℝ := A.card
  let b : ℝ := B.card
  let s : ℝ := bestStar H
  let x := Real.sqrt (a*b)
  let y := Real.sqrt ((N-a)*(N-b))
  have hs : 0≤s := Nat.cast_nonneg _
  have ha : 0≤a := Nat.cast_nonneg _
  have hb : 0≤b := Nat.cast_nonneg _
  have haN : a≤N := by dsimp [a,N]; exact_mod_cast Finset.card_le_card hA
  have hbN : b≤N := by dsimp [b,N]; exact_mod_cast Finset.card_le_card hB
  have hx : 0≤x := Real.sqrt_nonneg _
  have hy : 0≤y := Real.sqrt_nonneg _
  have hx2 : x^2=a*b := Real.sq_sqrt (mul_nonneg ha hb)
  have hy2 : y^2=(N-a)*(N-b) := Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr haN) (sub_nonneg.mpr hbN))
  have hn : 0≤N := ha.trans haN
  have hxN : x≤N := (sq_le_sq₀ hx hn).mp (by rw [hx2,pow_two]; exact mul_le_mul haN hbN hb hn)
  have hsq : (2*x)^2 ≤ (a+b)^2 := by nlinarith only [sq_nonneg (a-b),hx2]
  have hxy : y ≤ N-x := (sq_le_sq₀ hy (sub_nonneg.mpr hxN)).mp (by
    have h := mul_le_mul_of_nonneg_left ((sq_le_sq₀ (by positivity) (by positivity)).mp hsq) hn
    nlinarith only [h, hx2, hy2])
  have hh : (N-s)*x≤s*y := two_family_odds H A B hH hA hB hab
  by_cases hn0 : N=0
  · have ha0 : a=0 := le_antisymm (haN.trans_eq hn0) ha
    change a*b ≤ s^2
    rw [ha0,zero_mul]
    positivity
  have h := (mul_le_mul_of_nonneg_left hxy hs).trans' hh
  have ht : N*x ≤ N*s := by nlinarith only [h]
  have hxs := le_of_mul_le_mul_left ht (lt_of_le_of_ne hn (Ne.symm hn0))
  change a*b ≤ s^2
  rw [← hx2]
  exact pow_le_pow_left₀ hx hxs _

theorem product_all (H : Finset (Finset ι)) (hH : Hereditary H) (hN : ∃ X ∈ H, X.Nonempty)
    (k : ℕ) (hk : 2≤k) (A : Fin k → Finset (Finset ι)) (hA : ∀ i, A i ⊆ H)
    (hcross : ∀ i j, i ≠ j → Cross (A i) (A j)) :
    (∏ i, (A i).card) ≤ (bestStar H)^k := by
  let n := fun i => ((A i).card:ℝ)
  let s : ℝ := bestStar H
  have hs : 0 < s := by dsimp [s]; exact_mod_cast bestStar_positive H hN
  have hnn (i : Fin k) : 0≤n i := Nat.cast_nonneg _
  have hpair (i j : Fin k) (h : i≠j) : n i*n j≤s^2 :=
    product_two H (A i) (A j) hH (hA i) (hA j) (hcross i j h)
  have hprod : (∏ i, n i) ≤ s^k := by
    by_cases h : ∀ i, n i≤s
    · have hh := Finset.prod_le_prod (s := Finset.univ) (fun i _ => hnn i) (fun i _ => h i)
      simpa using hh
    · push Not at h
      obtain ⟨i,hi⟩ := h
      have hi0 := hs.trans hi
      have hrest : (∏ j ∈ Finset.univ.erase i, n j) ≤ (s^2/n i)^(k-1) := by
        have he (j : Fin k) (hj : j ∈ Finset.univ.erase i) : n j ≤ s^2/n i :=
          (le_div_iff₀ hi0).2 (by simpa only [mul_comm] using hpair j i (Finset.ne_of_mem_erase hj))
        have hh := Finset.prod_le_prod (s := Finset.univ.erase i) (fun j _ => hnn j) he
        simpa only [Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin] using hh
      have hstep : (s^2/n i)^(k-1)*n i=(s^2/n i)^(k-2)*s^2 := by
        rw [show k-1=(k-2)+1 by omega,pow_succ]
        field_simp
      calc
        _ = (∏ j ∈ Finset.univ.erase i, n j)*n i := (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
        _ ≤ (s^2/n i)^(k-1)*n i := mul_le_mul_of_nonneg_right hrest hi0.le
        _ = (s^2/n i)^(k-2)*s^2 := hstep
        _ ≤ s^(k-2)*s^2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
            ((div_le_iff₀ hi0).2 (by nlinarith only [mul_le_mul_of_nonneg_left hi.le hs.le])) _) (sq_nonneg _)
        _ = s^k := by rw [← pow_add,show k-2+2=k by omega]
  dsimp [n,s] at hprod
  exact_mod_cast hprod

#print axioms product_all
end
end OSP.Borg

namespace OSP.Borg
open scoped BigOperators
open Finset
noncomputable section
open Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def compatible (H B : Finset (Finset ι)) : Finset (Finset ι) :=
  H.filter (fun X => ∀ Y ∈ B, (X ∩ Y).Nonempty)

theorem compatible_loss (H B : Finset (Finset ι)) (hH : Hereditary H)
    (hN : ∃ X ∈ H, X.Nonempty) (hB : B ⊆ H) (hcross : Cross B B) :
    ((H.card:ℝ)-bestStar H)*B.card ≤ (bestStar H:ℝ)*(H.card-(compatible H B).card) := by
  let N : ℝ := H.card
  let b : ℝ := B.card
  let s : ℝ := bestStar H
  let a : ℝ := (compatible H B).card
  let c := N-a
  have hb0 : 0≤b := Nat.cast_nonneg _
  have ha : 0≤a := Nat.cast_nonneg _
  have hs : 0<s := by dsimp [s]; exact_mod_cast bestStar_positive H hN
  have hhalf : 2*s ≤ N := by dsimp [s,N]; exact_mod_cast star_half H hH
  have hN0 : 0<N := by linarith only [hs,hhalf]
  have hNs : 0<N-s := by linarith only [hs,hhalf]
  have hbN : b≤N := by dsimp [b,N]; exact_mod_cast Finset.card_le_card hB
  have hac : compatible H B ⊆ H := Finset.filter_subset _ _
  have haN : a≤N := by dsimp [a,N]; exact_mod_cast Finset.card_le_card hac
  have hc : 0≤c := sub_nonneg.mpr haN
  have hb : b≤s := (sq_le_sq₀ hb0 hs.le).mp (by
    rw [pow_two]; exact product_two H B B hH hB hB hcross)
  change (N-s)*b ≤ s*c
  by_cases hbig : N-s ≤ c
  · exact (mul_le_mul_of_nonneg_left hb hNs.le).trans (by
      rw [mul_comm (N-s) s]; exact mul_le_mul_of_nonneg_left hbig hs.le)
  · have hC : Cross (compatible H B) B := fun X hX => (Finset.mem_filter.mp hX).2
    have Hodd := two_family_odds H (compatible H B) B hH hac hB hC
    change (N-s)*Real.sqrt (a*b) ≤ s*Real.sqrt ((N-a)*(N-b)) at Hodd
    have hq := pow_le_pow_left₀ (mul_nonneg hNs.le (Real.sqrt_nonneg _)) Hodd 2
    rw [mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg ha hb0),
      Real.sq_sqrt (mul_nonneg hc (sub_nonneg.mpr hbN))] at hq
    let w := (N-s)^2*N-((N-s)^2-s^2)*c
    have hw : s*(N-s)*N ≤ w := by
      have hcoef : 0≤(N-s)^2-s^2 := sub_nonneg.mpr (pow_le_pow_left₀ hs.le (by linarith only [hhalf]) 2)
      have hh := mul_le_mul_of_nonneg_left (le_of_not_ge hbig) hcoef
      dsimp [w]
      nlinarith only [hh]
    have hbw : w*b≤s^2*c*N := by
      dsimp only [w,c]
      nlinarith only [hq]
    have hh := (mul_le_mul_of_nonneg_right hw hb0).trans hbw
    have h : ((N-s)*b)*(s*N)≤(s*c)*(s*N) := by nlinarith only [hh]
    exact le_of_mul_le_mul_right h (mul_pos hs hN0)

theorem sum_all (H : Finset (Finset ι)) (hH : Hereditary H) (hN : ∃ X ∈ H, X.Nonempty)
    (k : ℕ) (A : Fin k → Finset (Finset ι)) (hA : ∀ i, A i ⊆ H)
    (hcross : ∀ i j, i ≠ j → Cross (A i) (A j)) :
    (∑ i, (A i).card) ≤ max H.card (k*bestStar H) := by
  let U := Finset.univ.biUnion A
  let G := compatible U U
  let E := compatible H G
  let out := fun i => A i \ G
  have hU : U ⊆ H := by
    intro X hx
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
    exact hA i hi
  have hG : G ⊆ H := (Finset.filter_subset _ _).trans hU
  have hGG : Cross G G := by
    intro X hX Y hY
    exact (Finset.mem_filter.mp hX).2 _ (Finset.mem_filter.mp hY).1
  have hUE : U ⊆ E := by
    intro X hx
    refine Finset.mem_filter.mpr ⟨hU hx,?_⟩
    intro Y hy
    rw [Finset.inter_comm]
    exact (Finset.mem_filter.mp hy).2 _ hx
  have hmem (X : Finset ι) (i j : Fin k) (hij : i≠j) (hi : X ∈ A i) (hj : X ∈ A j) : X ∈ G := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩,?_⟩
    intro Y hy
    obtain ⟨t,_,ht⟩ := Finset.mem_biUnion.mp hy
    by_cases h : i=t
    · subst t
      exact hcross j i hij.symm X hj Y ht
    · exact hcross i t h X hi Y ht
  have hOut : (((Finset.univ : Finset (Fin k)) : Set (Fin k))).PairwiseDisjoint out := by
    intro i hi j hj hij
    rw [Function.onFun,Finset.disjoint_left]
    intro X hXi hXj
    have ⟨hi,hn⟩ := Finset.mem_sdiff.mp hXi
    exact hn (hmem X i j hij hi (Finset.mem_sdiff.mp hXj).1)
  have hO : (Finset.univ.biUnion out) ⊆ E \ G := by
    intro X hx
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_sdiff.mpr ⟨hUE (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,(Finset.mem_sdiff.mp hi).1⟩),
      (Finset.mem_sdiff.mp hi).2⟩
  have hOb := Finset.card_le_card hO
  have hGE : G ⊆ E := (Finset.filter_subset _ _).trans hUE
  rw [Finset.card_biUnion hOut,Finset.card_sdiff_of_subset hGE] at hOb
  have hpart (i : Fin k) : (A i).card = (out i).card+((A i) ∩ G).card := by
    have hh := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left (s₁ := A i) (s₂ := G))
    have ho : A i \ (A i ∩ G) = out i := by ext X; simp [out]
    rwa [ho,eq_comm] at hh
  have hSum : (∑ i, (A i).card) ≤ E.card+ (k-1)*G.card := by
    by_cases hk : k=0
    · subst k
      simp
    have hb : (∑ i : Fin k, ((A i) ∩ G).card) ≤ k*G.card := by
      have hh := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) =>
        Finset.card_le_card (Finset.inter_subset_right (s₁ := A i) (s₂ := G)))
      simpa using hh
    have hgl := Finset.card_le_card hGE
    simp only [hpart,Finset.sum_add_distrib]
    nlinarith only [hb,hOb,hgl,show k*G.card=(k-1)*G.card+G.card by
      rw [← Nat.add_one_mul,Nat.sub_add_cancel (show 1≤k by omega)],Nat.sub_add_cancel hgl]
  let N : ℝ := H.card
  let s : ℝ := bestStar H
  let b : ℝ := G.card
  let c : ℝ := H.card-(E.card:ℝ)
  let K : ℝ := k
  have hs : 0<s := by dsimp [s]; exact_mod_cast bestStar_positive H hN
  have hb0 : 0≤b := Nat.cast_nonneg _
  have hb : b≤s := (sq_le_sq₀ hb0 hs.le).mp (by rw [pow_two]; exact product_two H G G hH hG hG hGG)
  have hLoss : (N-s)*b≤s*c := compatible_loss H G hH hN hG hGG
  by_cases hk0 : k=0
  · subst k
    simp
  have hmain : ((∑ i, (A i).card):ℝ) ≤ N-c+(K-1)*b := by
    have h := (show ((∑ i, (A i).card):ℝ) ≤ E.card+((k-1:ℕ):ℝ)*b by dsimp [b]; exact_mod_cast hSum)
    rw [Nat.cast_sub (show 1≤k by omega)] at h
    dsimp [N,c,K]
    push_cast at h
    linarith only [h]
  have hc : (N/s-1)*b≤c := by
    rw [show (N/s-1)*b=((N-s)*b)/s by field_simp]
    exact (div_le_iff₀ hs).2 (by simpa [mul_comm] using hLoss)
  have hh : ((∑ i, (A i).card):ℝ) ≤ N+(K-N/s)*b := by nlinarith only [hmain,hc]
  by_cases hk : K≤N/s
  · have hFin : ((∑ i, (A i).card):ℝ)≤N :=
      hh.trans (by nlinarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hk) hb0])
    exact (show (∑ i, (A i).card) ≤ H.card by dsimp [N] at hFin; exact_mod_cast hFin).trans (le_max_left _ _)
  · have hFin : ((∑ i, (A i).card):ℝ)≤K*s := by
      have hmid := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr (le_of_not_ge hk))
      nlinarith only [hh,hmid,show (N/s)*s=N by field_simp]
    exact (show (∑ i, (A i).card) ≤ k*bestStar H by dsimp [K,s] at hFin; exact_mod_cast hFin).trans (le_max_right _ _)

#print axioms sum_all
end
end OSP.Borg

namespace OSP.Borg
open scoped BigOperators
open Finset
noncomputable section
open Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Admissible (H : Finset (Finset ι)) (k : ℕ) :=
  {A : Fin k → Finset (Finset ι) // (∀ i, A i ⊆ H) ∧ ∀ i j, i≠j → Cross (A i) (A j)}

theorem star_attain (H : Finset (Finset ι)) (hN : ∃ X ∈ H, X.Nonempty) :
    ∃ i : ι, (star H i).card=bestStar H := by
  obtain ⟨X,_,i,_⟩ := hN
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => (star H i).card) ⟨i,Finset.mem_univ _⟩
  exact ⟨j,le_antisymm (star_maximal H j) (Finset.sup_le fun i hi => hj i hi)⟩

def repeatStar (H : Finset (Finset ι)) (k : ℕ) (i : ι) : Admissible H k :=
  ⟨fun _ => star H i,fun _ => Finset.filter_subset _ _,fun _ _ _ => cross_star H i⟩

def oneFull (H : Finset (Finset ι)) {k : ℕ} (i₀ : Fin k) : Admissible H k := by
  refine ⟨fun i => if i=i₀ then H else ∅, ?_,?_⟩
  · intro i
    by_cases hi : i=i₀ <;> simp [hi]
  · intro i j hij
    by_cases hi : i=i₀
    · have hj : j≠i₀ := fun hj => hij (hi.trans hj.symm)
      simp [hi,hj,Cross]
    · simp [hi,Cross]

/-- Borg's Conjecture 3.2: the exact maximum sum. -/
theorem borg_conjecture_3_2 (H : Finset (Finset ι)) (hH : Hereditary H)
    (hN : ∃ X ∈ H, X.Nonempty) (k : ℕ) (hk : 2≤k) :
    IsGreatest (Set.range (fun A : Admissible H k => ∑ i, (A.1 i).card))
      (max H.card (k*bestStar H)) := by
  constructor
  · obtain ⟨i,hi⟩ := star_attain H hN
    by_cases h : H.card ≤ k*bestStar H
    · exact ⟨repeatStar H k i, by simp [repeatStar,hi,max_eq_right h]⟩
    · let i₀ : Fin k := ⟨0,by omega⟩
      refine ⟨oneFull H i₀,?_⟩
      change (∑ i : Fin k, (if i=i₀ then H else ∅).card) = max H.card (k*bestStar H)
      have he (i : Fin k) : (if i=i₀ then H else ∅).card = if i=i₀ then H.card else 0 := by split <;> simp
      simp [he,max_eq_left (le_of_not_ge h)]
  · intro v hv
    obtain ⟨A,rfl⟩ := hv
    exact sum_all H hH hN k A.1 A.2.1 A.2.2

/-- Borg's Conjecture 3.5: the exact maximum product. -/
theorem borg_conjecture_3_5 (H : Finset (Finset ι)) (hH : Hereditary H)
    (hN : ∃ X ∈ H, X.Nonempty) (k : ℕ) (hk : 2≤k) :
    IsGreatest (Set.range (fun A : Admissible H k => ∏ i, (A.1 i).card))
      ((bestStar H)^k) := by
  constructor
  · obtain ⟨i,hi⟩ := star_attain H hN
    exact ⟨repeatStar H k i, by simp [repeatStar,hi]⟩
  · intro v hv
    obtain ⟨A,rfl⟩ := hv
    exact product_all H hH hN k hk A.1 A.2.1 A.2.2

#print axioms borg_conjecture_3_2
#print axioms borg_conjecture_3_5
end
end OSP.Borg
