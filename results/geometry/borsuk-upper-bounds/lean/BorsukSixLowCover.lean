import BorsukSixDirectedAxis
open scoped BigOperators
namespace OSP.Borsuk

theorem lower_half_normal_cover (x : Fin 5 → ℝ) :
    (∃ j : Fin 5, ∃ b : Bool, AxisFiveNormal (547/500) j (wordSign b) x) ∨
    ∃ e : EvenWord 5, LowerHalf (547/500) (signedFrame (fun k => wordSign (e.1 k)) x) := by
  classical
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i : Fin 5 => |x i|)
    ⟨0,Finset.mem_univ _⟩
  let e0 : EvenWord 5 := ⟨fun _ => false,by simp [wordSign]⟩
  let score (e : EvenWord 5) := ∑ i, wordSign (e.1 i)*x i
  obtain ⟨e,_,he⟩ := Finset.exists_max_image Finset.univ score
    ⟨e0,Finset.mem_univ _⟩
  let a : ℝ := 1+547/500
  have ha : 0 ≤ a := by norm_num [a]
  by_cases hx : score e ≤ a*|x j|
  · left
    let b := if x j<0 then true else false
    have hB : wordSign b*x j = |x j| := by
      by_cases h:x j<0 <;> simp [b,h,wordSign,abs_of_neg,abs_of_nonneg,le_of_not_gt]
    refine ⟨j,b,?_⟩
    unfold AxisFiveNormal
    rw [hB]
    refine ⟨abs_nonneg _,fun i => hj i (Finset.mem_univ _),fun E hE hEP => ?_⟩
    obtain ⟨w,hw⟩ := signedWord hE hEP
    have h := (he w (Finset.mem_univ _)).trans hx
    have hw' (i : Fin 5) := congrFun hw i
    simpa only [score,hw',a] using h
  · right
    refine ⟨e,?_⟩
    let E (i : Fin 5) := wordSign (e.1 i)
    have hE (i : Fin 5) : (E i)^2=1 := wordSign_sq _
    let y := signedFrame E x
    change LowerHalf (547/500) y
    refine ⟨?_,?_⟩
    · intro i k hik
      let F := flipAt (flipAt E i) k
      have hF (j : Fin 5) : (F j)^2=1 := by
        by_cases hj:j=k <;> by_cases hi:j=i <;> simp [F,flipAt,hj,hi,hE]
      have hP : (∏ j,F j)=1 := by
        dsimp [F]
        rw [prod_flip,prod_flip,neg_neg]
        exact e.2
      obtain ⟨f,hf⟩ := signedWord hF hP
      have hm := he f (Finset.mem_univ _)
      change (∑ j, wordSign (f.1 j)*x j) ≤ ∑ j,E j*x j at hm
      have hf' (j : Fin 5) := congrFun hf j
      simp only [hf'] at hm
      have hz := sum_split_pair (fun j => F j*x j) hik
      have hz' := sum_split_pair (fun j => E j*x j) hik
      have hsum : (∑ j ∈ others i k,F j*x j)=∑ j ∈ others i k,E j*x j := by
        apply Finset.sum_congr rfl
        intro j hj
        obtain ⟨hj1,hj2⟩ := mem_others.mp hj
        simp [F,flipAt,hj1,hj2]
      have hFi : F i*x i = -(E i*x i) := by simp [F,flipAt,hik,neg_mul]
      have hFk : F k*x k = -(E k*x k) := by simp [F,flipAt,Ne.symm hik,neg_mul]
      rw [hsum,hFi,hFk] at hz
      change 0 ≤ E i*x i+E k*x k
      linarith only [hm,hz,hz']
    · intro i
      have habs := signed_abs_eq (x:=x) hE i
      change |y i|=|x i| at habs
      rw [habs]
      have hm := mul_le_mul_of_nonneg_left (hj i (Finset.mem_univ _)) ha
      change a*|x i| ≤ a*|x j| at hm
      change a*|x i| ≤ score e
      exact hm.trans (lt_of_not_ge hx).le

#print axioms lower_half_normal_cover
end OSP.Borsuk
