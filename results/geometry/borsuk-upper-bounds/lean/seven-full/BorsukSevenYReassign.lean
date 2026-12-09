import BorsukSevenOldX
import BorsukSevenFirstAxis
import BorsukSevenUnitAngular
open scoped BigOperators
namespace OSP.Borsuk

theorem seven_max_tail_pos {x : Fin 6 → ℝ} (hx : RetainedCorner x) (h0 : 0 ≤ x 0)
    (he : 0 < energy x) :
    ∃ j : Fin 6, j≠0 ∧ 0 < x j ∧ (∀ k, k≠0 → |x k|≤x j) := by
  have hne : (tails (0:Fin 6)).Nonempty := Finset.card_pos.mp (by rw [tails_card]; decide)
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image (tails (0:Fin 6)) x hne
  have hj0 := (Finset.mem_erase.mp hj).1
  have hAbs (k : Fin 6) (hk : k≠0) : |x k| ≤ x j := by
    have hkt : k∈tails 0 := Finset.mem_erase.mpr ⟨hk,Finset.mem_univ _⟩
    by_cases h : 0 ≤ x k
    · rw [abs_of_nonneg h]; exact hmax _ hkt
    · obtain ⟨l,hl,hlt⟩ := (tails (0:Fin 6)).exists_mem_ne (show 1 < (tails (0:Fin 6)).card by rw [tails_card]; decide) k
      rw [abs_of_neg (lt_of_not_ge h)]
      have hxk := hx.1.1 l k hlt
      linarith only [hxk,hmax l hl]
  refine ⟨j,hj0,?_ ,hAbs⟩
  by_contra! hJ
  have hz (k : Fin 6) (hk : k≠0) : x k=0 :=
    abs_nonpos_iff.mp ((hAbs k hk).trans hJ)
  have hs := Finset.sum_erase_add Finset.univ x (Finset.mem_univ (0:Fin 6))
  have hzs : (∑ k ∈ tails 0,x k)=0 :=
    Finset.sum_eq_zero fun k hk => hz k (Finset.mem_erase.mp hk).1
  change (∑ k ∈ tails 0,x k)+x 0=∑ k,x k at hs
  have ha := hx.1.2 0
  rw [abs_of_nonneg h0] at ha
  have hx0 : x 0=0 := by linarith only [ha,hs,hzs,h0]
  have hAll (k : Fin 6) : x k=0 := by
    by_cases hk:k=0
    · simpa only [hk] using hx0
    · exact hz k hk
  simp [energy,hAll] at he

theorem seven_y_even_reassign {x : Fin 6 → ℝ} {j : Fin 6}
    (hx : RetainedCorner x) (hj : j≠0) (h1 : x j=1)
    (hxn : ∀ k, 0 ≤ x k) (hmax : ∀ k,k≠0 → |x k|≤1) :
    SevenMinusKeep x ∨ ∃ T, SevenYData (x 0) T 0 (Real.sqrt (energy x)) ∧
       (∑ k ∈ others 0 j, |x k|)=T ∧ (∀ k ∈ others 0 j,|x k|≤1) := by
  let D := others (0:Fin 6) j
  let T := ∑ k∈D,|x k|
  let n := Real.sqrt (energy x)
  have hT : T=(∑ k∈D,x k) := Finset.sum_congr rfl fun k _ => abs_of_nonneg (hxn k)
  have hS := sum_split_pair x (Ne.symm hj)
  change (∑ k,x k)=(∑ k∈D,x k)+x 0+x j at hS
  rw [← hT,h1] at hS
  by_cases h : 1-T ≤ (189/1000)*(x 0+n)
  · left
    apply seven_minus_keep_max_even hx hxn (b:=1)
    · exact fun k hk => (le_abs_self _).trans (hmax k hk)
    · linarith only [h,hS]
  · right
    have hh := hx.1.2 j
    rw [h1,abs_one] at hh
    have hAT : 1≤x 0+T := by linarith only [hh,hS]
    have hc := seven_y_of_tail_coordinates (y:=x) (A:=x 0) (T:=T) (g:=0) hj rfl h1 le_rfl (hxn 0) hAT
      (fun k _ => abs_nonneg _) (by simp [T,D])
      (Or.inl ⟨by norm_num,by linarith only [le_of_not_ge h]⟩)
    exact ⟨T,hc.1,rfl,fun k hk => hmax k (mem_others.mp hk).2⟩

theorem seven_y_odd_reassign {x : Fin 6 → ℝ} {j l : Fin 6}
    (hx : RetainedCorner x) (hj : j≠0) (hl : l≠0) (hjl : j≠l) (h1 : x j=1)
    (hneg : x l<0) (hmax : ∀ k,k≠0 → |x k|≤1) :
    SevenMinusKeep x ∨ ∃ T, SevenYData (x 0) T (-x l) (Real.sqrt (energy x)) ∧
       (∑ k ∈ others 0 j, |x k|)=T+3*(-x l) ∧
       (∀ k ∈ tails j,-x l≤|x k|) ∧ (∀ k ∈ others 0 j,|x k|≤1) := by
  let D := others (0:Fin 6) j
  let g := -x l
  let T := (∑ k∈D,|x k|)-3*g
  let n := Real.sqrt (energy x)
  have hg : 0 ≤ g := neg_nonneg.mpr hneg.le
  have hA : g ≤ x 0 := by linarith only [hx.1.1 0 l (Ne.symm hl)]
  have hp (k : Fin 6) (hk : k≠l) : g≤x k := by linarith only [hx.1.1 k l hk]
  have hD : l∈D := mem_others.mpr ⟨Ne.symm hjl,hl⟩
  let S := xcoreCommon j l
  have hDS : D.erase l=S := by
    ext k
    simp only [D,S,xcoreCommon,Finset.mem_erase,mem_others]
    tauto
  have hM := Finset.sum_erase_add D (fun k => |x k|) hD
  rw [hDS,abs_of_neg hneg] at hM
  have hT : (∑ k∈D, |x k|)=T+3*g := by dsimp [T]; ring
  have hSg : (∑ k∈S,|x k|)=(∑ k∈S,x k) := by
    apply Finset.sum_congr rfl
    intro k hk
    exact abs_of_nonneg (hg.trans (hp k (mem_others.mp ((Finset.mem_erase.mp hk).2)).1))
  rw [hSg,hT] at hM
  change (∑ k∈S,x k)+g=T+3*g at hM
  have hSig := sum_split_pair x hjl
  have h0O : (0:Fin 6)∈others j l := mem_others.mpr ⟨Ne.symm hl,Ne.symm hj⟩
  have hO := Finset.sum_erase_add (others j l) x h0O
  change (∑ k∈S,x k)+x 0=∑ k∈others j l,x k at hO
  have hgl : x l= -g := by simp [g]
  rw [hgl] at hSig
  have hZ : (∑ k,x k)=(x 0)+1+T+g := by rw [h1] at hSig; linarith only [hM,hO,hSig]
  have hA' := retain_six_balance hx hjl hneg
  have hAT : 1 ≤ x 0+T := by
    rw [h1] at hA'
    change 2*g ≤ (∑ k∈others j l,x k)-1 at hA'
    linarith only [hA',hO,hM]
  have hcheck : (1-T ≤ (189/1000)*(x 0+n)+(14/100)*g) ∨
      (1-T ≤ (23/100)*(x 0+n)+(17/100)*g ∧ 1≤4*g) →
        SevenMinusKeep x := by
    intro h
    refine seven_minus_keep_max_odd hx hl hg hA (show x l= -g by simp [g]) (fun k _ hk => hp k hk)
      (b:=1) (fun k hk _ => (le_abs_self _).trans (hmax k hk)) ?_
    rcases h with h|⟨h,hg'⟩
    · left; linarith only [h,hZ]
    · right; exact ⟨by linarith only [h,hZ],hg'⟩
  by_cases h : (g≤1/4 ∧ 1-T ≤ (189/1000)*(x 0+n)+(14/100)*g) ∨
      (1/4≤g ∧ 1-T ≤ (23/100)*(x 0+n)+(17/100)*g)
  · left
    rcases h with ⟨_,h⟩|⟨hc,h⟩
    · exact hcheck (Or.inl h)
    · exact hcheck (Or.inr ⟨h,by linarith only [hc]⟩)
  · right
    have hall (k : Fin 6) : g≤|x k| := by
      by_cases hk:k=l
      · subst k; exact (abs_of_neg hneg).ge
      · exact (hp k hk).trans (le_abs_self _)
    have ht : (g≤1/4 ∧ (189/1000)*(x 0+n)+(14/100)*g ≤ 1-T) ∨
      (1/4≤g ∧ (23/100)*(x 0+n)+(17/100)*g ≤ 1-T) := by
      by_cases H:g≤1/4
      · exact Or.inl ⟨H,le_of_not_ge (fun hn => h (Or.inl ⟨H,hn⟩))⟩
      · have HG := le_of_not_ge H
        exact Or.inr ⟨HG,le_of_not_ge (fun hn => h (Or.inr ⟨HG,hn⟩))⟩
    have hc := seven_y_of_tail_coordinates (y:=x) (A:=x 0) hj rfl h1 hg hA hAT (fun k _ => hall k) hT ht
    exact ⟨T,hc.1,hT,fun k _ => hall k,fun k hk => hmax k (mem_others.mp hk).2⟩

theorem seven_retained_scale {x : Fin 6 → ℝ} {t : ℝ}
    (ht : 0<t) (hx : RetainedCorner x) : RetainedCorner (fun k => t*x k) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i j hij
    have hh := mul_nonneg ht.le (hx.1.1 i j hij)
    nlinarith only [hh]
  · intro j
    simp only [abs_mul,abs_of_pos ht,← Finset.mul_sum]
    have h := mul_le_mul_of_nonneg_left (hx.1.2 j) ht.le
    nlinarith only [h]
  · intro i hi j hij
    have hn : x i<0 := neg_of_mul_neg_right hi ht.le
    have hm := mul_le_mul_of_nonneg_left (hx.2 i hn j hij) ht.le
    simp only [← Finset.mul_sum]
    nlinarith only [hm]

theorem seven_y_reassign_normalized {x : Fin 6 → ℝ} {j : Fin 6}
    (hx : RetainedCorner x) (h0 : 0≤x 0) (hj : j≠0) (h1 : x j=1)
    (hmax : ∀ k,k≠0 → |x k|≤1) :
    SevenMinusKeep x ∨ ∃ T g, SevenYData (x 0) T g (Real.sqrt (energy x)) ∧
       (∑ k ∈ others 0 j, |x k|)=T+3*g ∧
       (∀ k ∈ tails j,g≤|x k|) ∧ (0<g → ∃ l, x l<0) := by
  by_cases h : ∀ k,0≤x k
  · rcases seven_y_even_reassign hx hj h1 h hmax with h'|⟨T,hT,hSum,_⟩
    · exact Or.inl h'
    · refine Or.inr ⟨T,0,hT,by simpa using hSum,fun k _ => abs_nonneg _,?_⟩
      norm_num
  · push Not at h
    obtain ⟨l,hl⟩ := h
    have hl0 : l≠0 := by intro h; subst l; linarith only [hl,h0]
    have hlj : j≠l := by intro h; subst l; linarith only [hl,h1]
    rcases seven_y_odd_reassign hx hj hl0 hlj h1 hl hmax with hkeep|⟨T,hT,hSum,hmin,_⟩
    · exact Or.inl hkeep
    · exact Or.inr ⟨T,-x l,hT,hSum,hmin,fun _ => ⟨l,hl⟩⟩

theorem seven_y_contact_normalize {x : Fin 6 → ℝ}
    (hx : RetainedCorner x) (h0 : 0≤x 0) (he : 0<energy x) :
    ∃ (j : Fin 6) (t : ℝ), j≠0 ∧ 0<t ∧
       let y := fun k => t*x k
       y j=1 ∧ (∀ k,k≠0 → |y k|≤1) ∧
       (SevenMinusKeep y ∨ ∃ T g, SevenYData (y 0) T g (Real.sqrt (energy y)) ∧
       (∑ k ∈ others 0 j, |y k|)=T+3*g ∧
       (∀ k ∈ tails j,g≤|y k|) ∧ (0<g → ∃ l, y l<0)) := by
  obtain ⟨j,hj,hJ,hmax⟩ := seven_max_tail_pos hx h0 he
  let t := (x j)⁻¹
  let y := fun k => t*x k
  have ht : 0<t := inv_pos.mpr hJ
  have h1 : y j=1 := inv_mul_cancel₀ hJ.ne'
  have hmax' (k : Fin 6) (hk : k≠0) : |y k|≤1 := by
    change |t*x k|≤1
    rw [abs_mul,abs_of_pos ht,← h1]
    exact mul_le_mul_of_nonneg_left (hmax k hk) ht.le
  exact ⟨j,t,hj,ht,h1,hmax',seven_y_reassign_normalized (seven_retained_scale ht hx)
    (mul_nonneg ht.le h0) hj h1 hmax'⟩

#print axioms seven_max_tail_pos
#print axioms seven_y_even_reassign
#print axioms seven_y_odd_reassign
#print axioms seven_y_contact_normalize
end OSP.Borsuk
