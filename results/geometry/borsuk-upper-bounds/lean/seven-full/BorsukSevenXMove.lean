import BorsukSevenPlusCombined
open scoped BigOperators
namespace OSP.Borsuk

def SevenXAxis (j : Fin 6) (b : Bool) (x : Fin 6 → ℝ) : Prop :=
  j ≠ 0 ∧ 17/200 ≤ -x 0 ∧ 84/125 ≤ wordSign b*x j ∧ ∀ i, |x i| ≤ wordSign b*x j

def SevenXCore (u : Fin 6 → ℝ) : Prop :=
  17/200 ≤ u 0 ∧ ∃ (i : Fin 6) (a : ℝ), i≠0 ∧ u 0 ≤ a ∧ u i= -a ∧
    (∀ k, k≠0 → k≠i → a ≤ u k ∧ u k ≤ 84/125) ∧
    (∀ k, k≠0 → 2*(u 0) ≤ (∑ j ∈ tails 0,|u j|)-2* |u k|)

theorem seven_plus_excess_reassign {e : EvenWord 6} {x : Fin 6 → ℝ}
    (he0 : e.1 0=false) (h : RetainedCorner (plusFrameSix e x))
    (h0 : plusFrameSix e x 0 ≤ -(17/200:ℝ)) :
    (∃ j b, SevenXAxis j b x) ∨ ∃ f : EvenWord 6, f.1 0=true ∧ SevenXCore (plusFrameSix f x) := by
  classical
  let y := plusFrameSix e x
  change RetainedCorner y at h
  change y 0 ≤ -(17/200:ℝ) at h0
  have hY : y 0=x 0 := by simp [y,plusFrameSix,signedFrame,he0,wordSign]
  have hn : y 0 < 0 := lt_of_le_of_lt h0 (by norm_num)
  have hpy (k : Fin 6) (hk : k≠0) : -y 0 ≤ y k := by
    linarith only [h.1.1 k 0 hk]
  have hne : (tails (0:Fin 6)).Nonempty := Finset.card_pos.mp (by rw [tails_card]; decide)
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image (tails (0:Fin 6)) y hne
  have hj0 : j≠0 := (Finset.mem_erase.mp hj).1
  by_cases hcut : (84/125:ℝ) ≤ y j
  · left
    refine ⟨j,e.1 j,hj0,(by linarith only [hY,h0]),hcut,?_⟩
    intro k
    have ha : |y k|=|x k| := signed_abs_eq (fun i => wordSign_sq (e.1 i)) k
    change |x k| ≤ y j
    rw [← ha]
    by_cases hk:k=0
    · rw [hk,abs_of_neg hn]
      exact hpy j hj0
    · rw [abs_of_nonneg (by linarith only [hpy k hk,hn])]
      exact hmax k (by simp [tails,hk])
  · right
    obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image (tails (0:Fin 6)) y hne
    have hi0 : i≠0 := (Finset.mem_erase.mp hi).1
    let E (k : Fin 6) := wordSign (e.1 k)
    let F := flipAt (flipAt E 0) i
    have hp : (∏ k,F k)=1 := by dsimp [F]; rw [prod_flip,prod_flip,neg_neg]; exact e.2
    have hf (k : Fin 6) : (F k)^2=1 := by
      by_cases h1:k=i <;> by_cases h2:k=0 <;> simp [F,flipAt,h1,h2,E,wordSign_sq]
    obtain ⟨f,hfE⟩ := signedWord hf hp
    let u := plusFrameSix f x
    have hs (k : Fin 6) : u k = if k=i ∨ k=0 then -y k else y k := by
      change wordSign (f.1 k)*x k = _
      rw [congrFun hfE k]
      by_cases h1:k=i <;> by_cases h2:k=0
      · exact (hi0 (h1.symm.trans h2)).elim
      all_goals simp [F,flipAt,h1,h2,hi0,Ne.symm hi0,E,y,plusFrameSix,signedFrame,neg_mul]
    have hu0 : u 0 = -y 0 := by simp [hs]
    have hui : u i = -y i := by simp [hs]
    have huT (k : Fin 6) (hk : k≠0) : |u k|=y k := by
      rw [hs]
      have hn' : 0 ≤ y k := by linarith only [hpy k hk,hn]
      by_cases hi':k=i
      · subst k; simp [abs_of_nonneg hn']
      · simp [hi',hk,abs_of_nonneg hn']
    refine ⟨f,wordSign_injective ?_,?_⟩
    · rw [congrFun hfE 0]
      simp [F,flipAt,Ne.symm hi0,E,he0,wordSign]
    · change SevenXCore u
      refine ⟨by linarith only [hu0,h0],i,y i,hi0,by simpa only [hu0] using hpy i hi0,hui,?_,?_⟩
      · intro k hk hki
        rw [hs,if_neg (by simp [hk,hki])]
        have hkt : k ∈ tails 0 := by simp [tails,hk]
        exact ⟨hmin k hkt,(hmax k hkt).trans (le_of_not_ge hcut)⟩
      · intro k hk
        rw [hu0,huT k hk]
        have hsum : (∑ j ∈ tails 0,|u j|) = ∑ j ∈ tails 0,y j :=
          Finset.sum_congr rfl (fun j hj => huT j (Finset.mem_erase.mp hj).1)
        rw [hsum]
        have ht := retain_six_balance h hk hn
        have hss := Finset.sum_erase_add (tails 0) y (show k ∈ tails 0 by simp [tails,hk])
        have hset : (tails 0).erase k=others k 0 := others_symm 0 k
        rw [hset] at hss
        linarith only [ht,hss]

theorem seven_xaxis_pair {j : Fin 6} {b : Bool} {x y : Fin 6 → ℝ}
    (ex : energy x=1) (ey : energy y=1) (hx : SevenXAxis j b x) (hy : SevenXAxis j b y) :
    -(17/200:ℝ) ≤ coordinatesDot x y := by
  let D := others (0:Fin 6) j
  let a := wordSign b*x j
  let c := wordSign b*y j
  have ha : (84/125:ℝ) ≤ a := hx.2.2.1
  have hc : (84/125:ℝ) ≤ c := hy.2.2.1
  have hF := wordSign_sq b
  have ha2 : a^2=(x j)^2 := by simp [a,mul_pow,hF]
  have hc2 : c^2=(y j)^2 := by simp [c,mul_pow,hF]
  have hx0 := hx.2.1
  have hy0 := hy.2.1
  have haSq := pow_le_pow_left₀ (by norm_num : 0 ≤ (84/125:ℝ)) ha 2
  have hcSq := pow_le_pow_left₀ (by norm_num : 0 ≤ (84/125:ℝ)) hc 2
  have hxSq := pow_le_pow_left₀ (by norm_num : 0 ≤ (17/200:ℝ)) hx0 2
  have hySq := pow_le_pow_left₀ (by norm_num : 0 ≤ (17/200:ℝ)) hy0 2
  have hax := sum_split_pair (fun k => (x k)^2) (Ne.symm hx.1)
  have hay := sum_split_pair (fun k => (y k)^2) (Ne.symm hx.1)
  change energy x=(∑ k ∈ D,(x k)^2)+(x 0)^2+(x j)^2 at hax
  change energy y=(∑ k ∈ D,(y k)^2)+(y 0)^2+(y j)^2 at hay
  rw [ex,← ha2] at hax
  rw [ey,← hc2] at hay
  let B : ℝ := 1-(84/125)^2-(17/200)^2
  have hbB : 0 ≤ B := by norm_num [B]
  have hD1 : (∑ k ∈ D,(x k)^2) ≤ B := by dsimp [B]; nlinarith only [hax,hxSq,haSq]
  have hD2 : (∑ k ∈ D,(y k)^2) ≤ B := by dsimp [B]; nlinarith only [hay,hySq,hcSq]
  have hC := Finset.sum_mul_sq_le_sq_mul_sq D x y
  have hP := mul_le_mul hD1 hD2 (show 0 ≤ ∑ k ∈ D,(y k)^2 by positivity) hbB
  have htail : -B ≤ ∑ k ∈ D,x k*y k := by nlinarith only [hC,hP,hbB]
  have hfront := mul_le_mul hx0 hy0 (by norm_num : 0 ≤ (17/200:ℝ)) (by linarith only [hx0])
  have hside := mul_le_mul ha hc (by norm_num : 0 ≤ (84/125:ℝ)) (by linarith only [ha])
  have hAC : a*c=x j*y j := by
    dsimp [a,c]
    calc
      _ = (wordSign b)^2*(x j*y j) := by ring
      _ = _ := by rw [hF,one_mul]
  rw [hAC] at hside
  have hs := sum_split_pair (fun k => x k*y k) (Ne.symm hx.1)
  change coordinatesDot x y=(∑ k ∈ D,x k*y k)+x 0*y 0+x j*y j at hs
  dsimp [B] at htail
  nlinarith only [hfront,hside,hs,htail]

#print axioms seven_plus_excess_reassign
#print axioms seven_xaxis_pair
end OSP.Borsuk
