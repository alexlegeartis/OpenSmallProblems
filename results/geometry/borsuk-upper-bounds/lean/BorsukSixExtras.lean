import BorsukSixRaisedBasic
open scoped BigOperators
namespace OSP.Borsuk

def signFiveInt (b : Bool) : ℤ := if b then -1 else 1

def signMatchFive (e f : Fin 5 → Bool) : Finset (Fin 5) :=
  Finset.univ.filter (fun i => e i=f i)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem extra_match_five (e f : Fin 5 → Bool)
    (he : (∏ i,signFiveInt (e i))=(-1:ℤ)) (hf : (∏ i,signFiveInt (f i))=(-1:ℤ))
    (h3 : e 3=f 3) (h4 : e 4=f 4) : 3 ≤ (signMatchFive e f).card := by
  classical
  have hdec : ∀ e f : Fin 5 → Bool,
      (∏ i,signFiveInt (e i))=(-1:ℤ) → (∏ i,signFiveInt (f i))=(-1:ℤ) →
      e 3=f 3 → e 4=f 4 → 3 ≤ (signMatchFive e f).card := by
    decide +revert
  exact hdec e f he hf h3 h4

theorem extra_match_neutral {x y : Fin 5 → ℝ} {e f : Fin 5 → Bool}
    (hx : ∀ i, wordSign (e i)*x i=|x i|) (hy : ∀ i, wordSign (f i)*y i=|y i|)
    {i : Fin 5} (hi : i ∈ signMatchFive e f) : x i*y i=|x i| * |y i| := by
  have h := (Finset.mem_filter.mp hi).2
  rw [← hx,← hy,h]
  calc
    _ = (wordSign (f i))^2*(x i*y i) := by rw [wordSign_sq,one_mul]
    _ = _ := by ring

theorem extra_energy_bound {x : Fin 5 → ℝ} {M : Finset (Fin 5)} (ex : energy x=1)
    {d : ℝ} (hd : 0 ≤ d) (hx : ∀ i ∈ M,d ≤ |x i|) (hM : 3 ≤ M.card) :
    (∑ i ∈ Mᶜ,(x i)^2) ≤ 1-3*d^2 := by
  have hx' : (∑ i ∈ M,d^2) ≤ ∑ i ∈ M,(x i)^2 := by
    apply Finset.sum_le_sum
    intro i hi
    simpa only [sq_abs] using pow_le_pow_left₀ hd (hx i hi) 2
  simp only [Finset.sum_const,nsmul_eq_mul] at hx'
  have hM' : (3:ℝ) ≤ (M.card:ℝ) := by exact_mod_cast hM
  have hp := mul_le_mul_of_nonneg_right hM' (sq_nonneg d)
  have hs := Finset.sum_add_sum_compl M (fun i => (x i)^2)
  change (∑ i ∈ M,(x i)^2)+(∑ i ∈ Mᶜ,(x i)^2)=energy x at hs
  rw [ex] at hs
  linarith only [hx',hp,hs]

theorem extra_pair_middle {x y : Fin 5 → ℝ} {e f : Fin 5 → Bool}
    (ex : energy x=1) (ey : energy y=1)
    (hx : ∀ i, wordSign (e i)*x i=|x i|) (hy : ∀ i, wordSign (f i)*y i=|y i|)
    (hxd : ∀ i, 81/250 ≤ |x i|) (hyd : ∀ i, 81/250 ≤ |y i|)
    (hm : 3 ≤ (signMatchFive e f).card) :
    -1+6*(81/250:ℝ)^2 ≤ coordinatesDot x y := by
  let M := signMatchFive e f
  let D : ℝ := 81/250
  have hN : (∑ i ∈ M,D^2) ≤ ∑ i ∈ M,x i*y i := by
    apply Finset.sum_le_sum
    intro i hi
    rw [extra_match_neutral hx hy hi,pow_two]
    exact mul_le_mul (hxd i) (hyd i) (by norm_num [D]) (abs_nonneg _)
  simp only [Finset.sum_const,nsmul_eq_mul] at hN
  have hm' : (3:ℝ) ≤ (M.card:ℝ) := by exact_mod_cast hm
  have hN' := mul_le_mul_of_nonneg_right hm' (sq_nonneg D)
  have ux := extra_energy_bound (M:=M) ex (by norm_num : 0 ≤ D) (fun i _ => hxd i) hm
  have uy := extra_energy_bound (M:=M) ey (by norm_num : 0 ≤ D) (fun i _ => hyd i) hm
  have hs := Finset.sum_mul_sq_le_sq_mul_sq Mᶜ x y
  have hS := mul_le_mul ux uy (by positivity) (by norm_num [D] : 0 ≤ 1-3*D^2)
  have hn : -(1-3*D^2) ≤ ∑ i ∈ Mᶜ,x i*y i := by
    nlinarith only [hs,hS,(by norm_num [D] : 0 ≤ 1-3*D^2)]
  have hp := Finset.sum_add_sum_compl M (fun i => x i*y i)
  change (∑ i ∈ M,x i*y i)+(∑ i ∈ Mᶜ,x i*y i)=coordinatesDot x y at hp
  change -1+6*D^2 ≤ coordinatesDot x y
  linarith only [hN,hN',hn,hp]

theorem extra_pair_odd_upper {x y : Fin 5 → ℝ} {e f : Fin 5 → Bool}
    (ex : energy x=1) (ey : energy y=1)
    (hx : ∀ i, wordSign (e i)*x i=|x i|) (hy : ∀ i, wordSign (f i)*y i=|y i|)
    (hxd : ∀ i, 81/250 ≤ |x i|) (hm : 3 ≤ (signMatchFive e f).card) :
    -Real.sqrt (1-3*(81/250:ℝ)^2) ≤ coordinatesDot x y := by
  let M := signMatchFive e f
  let D : ℝ := 81/250
  have hN : 0 ≤ ∑ i ∈ M,x i*y i := Finset.sum_nonneg
    (fun i hi => by rw [extra_match_neutral hx hy hi]; positivity)
  have ux := extra_energy_bound (M:=M) ex (by norm_num : 0 ≤ D) (fun i _ => hxd i) hm
  have uy := extra_energy_bound (M:=M) ey (show 0 ≤ (0:ℝ) by norm_num) (fun i _ => abs_nonneg (y i)) hm
  norm_num at uy
  have hs := Finset.sum_mul_sq_le_sq_mul_sq Mᶜ x y
  have hS := mul_le_mul ux uy (by positivity) (by norm_num [D] : 0 ≤ 1-3*D^2)
  have hsq : (Real.sqrt (1-3*D^2))^2=1-3*D^2 := Real.sq_sqrt (by norm_num [D])
  have hn : -Real.sqrt (1-3*D^2) ≤ ∑ i ∈ Mᶜ,x i*y i := by
    nlinarith only [hs,hS,hsq,Real.sqrt_nonneg (1-3*D^2)]
  have hp := Finset.sum_add_sum_compl M (fun i => x i*y i)
  change (∑ i ∈ M,x i*y i)+(∑ i ∈ Mᶜ,x i*y i)=coordinatesDot x y at hp
  change -Real.sqrt (1-3*D^2) ≤ coordinatesDot x y
  linarith only [hN,hn,hp]

#print axioms extra_match_five
#print axioms extra_pair_middle
#print axioms extra_pair_odd_upper
end OSP.Borsuk
