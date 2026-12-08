import CSS53Classify
import CSS53TriangleCases
import CSS53Antipodal
namespace OSP.CSS53
open scoped BigOperators
open OSP.CSS

lemma covers_mono_scale (K : Set Plane) (hK : Convex ℝ K) (h0 : (0:Plane)∈K)
    (r s : ℝ) (hr : 0≤r) (hrs : r≤s) (hc : CoversAt K r) : CoversAt K s := by
  intro x
  obtain ⟨z,hz,y,hy,hxy⟩ := hc x
  obtain ⟨p,hp,h⟩ := mass_scale K hK h0 (fun _ : Unit=>y)
    (fun _=>hy) (fun _=>r) (fun _=>hr) s (by simpa using hrs)
  exact ⟨z,hz,p,hp,by simpa [hxy] using congrArg (z+·) h.symm⟩

lemma anti_shell_ordered (K : Set Plane) (hK : Convex ℝ K)
    (a b c d : Plane) (u v w s k : ℝ) (hk : 1≤k)
    (hu : 0<u) (hv : 0<v) (hw : 0<w) (hs : 0<s)
    (ha : a∈planeLattice) (hc : c∈planeLattice) (hAC : cross a c≠0)
    (hr : a+b+c+d=0) (heb : b=(-k)•a)
    (h0 : u•a∈K) (h1 : v•b∈K) (h2 : w•c∈K) (h3 : s•d∈K) :
    CoversAt K (1/(u+v)+1/(w+s)) := by
  have hspan (x : Plane) : ∃ A B : ℝ, x=A•a+B•c :=
    ⟨_,_,cross_coords a c x hAC⟩
  have h1' : (-v*k)•a∈K := by rw [heb,smul_smul] at h1; simpa [mul_neg,neg_mul] using h1
  have hd : d=(k-1)•a-c := by
    rw [heb] at hr
    have h₁ := congrArg Prod.fst hr
    have h₂ := congrArg Prod.snd hr
    ext <;> simp [smul_eq_mul] at * <;> linarith
  exact antipodal_cover K hK a c ha hc hspan k u v w s hk hu hv hw hs h0 h1' h2 (hd ▸ h3)

lemma anti_shell (K : Set Plane) (hK : Convex ℝ K)
    (a b c d : Plane) (u v w s : ℝ)
    (hu : 0<u) (hv : 0<v) (hw : 0<w) (hs : 0<s)
    (ha : a∈planeLattice) (hb : b∈planeLattice) (hc : c∈planeLattice)
    (hr : a+b+c+d=0) (hAnti : Anti a b)
    (hFull : ∀ p : Plane, p≠0 → cross p a≠0 ∨ cross p b≠0 ∨ cross p c≠0 ∨ cross p d≠0)
    (h0 : u•a∈K) (h1 : v•b∈K) (h2 : w•c∈K) (h3 : s•d∈K) :
    CoversAt K (1/(u+v)+1/(w+s)) := by
  obtain ⟨k,hk,ha0,heb⟩ := hAnti
  have hAB : cross a b=0 := by rw [heb,cross_smul_r,cross_self,mul_zero]
  have hAC : cross a c≠0 := by
    intro hf
    have he := congrArg (cross a) hr
    simp only [cross_add_r,cross_self,hAB,hf,add_zero,zero_add] at he
    have hd0 : cross a d=0 := by simpa [cross] using he
    simpa [cross_self,hAB,hf,hd0] using hFull a ha0
  by_cases hLarge : 1≤k
  · exact anti_shell_ordered K hK a b c d u v w s k hLarge hu hv hw hs ha hc hAC hr heb h0 h1 h2 h3
  · obtain ⟨l,hl,hb0,hea⟩ := anti_swap (show Anti a b from ⟨k,hk,ha0,heb⟩)
    have hBC : cross b c≠0 := by
      rw [heb,cross_smul_l]
      exact mul_ne_zero (by linarith) hAC
    have hr' : b+a+c+d=0 := by simpa [add_comm a b] using hr
    have hea' : a=(-k⁻¹)•b := by
      rw [heb,smul_smul,neg_mul_neg,inv_mul_cancel₀ hk.ne',one_smul]
    have H := anti_shell_ordered K hK b a c d v u w s k⁻¹
      (one_le_inv₀ hk |>.2 (le_of_not_ge hLarge)) hv hu hw hs hb hc hBC hr' hea' h1 h0 h2 h3
    simpa [add_comm v u] using H

lemma anti_scale_alike (t : ℝ) (ht : 1≤t) : 1/(1+1:ℝ)+1/(t+t)≤threshold t := by
  unfold threshold
  have hh : (1+t:ℝ)≤t+t := by linarith
  have h1 := one_div_le_one_div_of_le (show 0<1+t by positivity) hh
  norm_num
  simpa [one_div] using h1

lemma anti_scale_mixed (t : ℝ) (ht : 1≤t) : 1/(1+t)+1/(1+t)≤threshold t := by
  unfold threshold
  have hh : 1/(1+t)≤(1:ℝ)/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

theorem weighted_quad_cover (K : Set Plane) (hK : Convex ℝ K) (hz : (0:Plane)∈K)
    (a b c d : Plane) (t : ℝ) (ht : 1≤t)
    (ha : a∈planeLattice) (hb : b∈planeLattice) (hc : c∈planeLattice) (hd : d∈planeLattice)
    (hSum : a+b+c+d=0) (hSpan : Submodule.span ℝ (Set.range (![a,b,c,d] : Fin 4→Plane))=⊤)
    (h0 : a∈K) (h1 : b∈K) (h2 : t•c∈K) (h3 : t•d∈K) :
    CoversAt K (threshold t) := by
  have hFull (p : Plane) (hp : p≠0) : cross p a≠0 ∨ cross p b≠0 ∨ cross p c≠0 ∨ cross p d≠0 := by
    obtain ⟨i,hi⟩ := cross_nonzero_of_span _ hSpan p hp
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr (Or.inl hi))
    · exact Or.inr (Or.inr (Or.inr hi))
  have hp : 0<t := by linarith
  cases classify a b c d hSum hSpan with
  | ab H =>
    apply covers_mono_scale K hK hz _ _ (by positivity) (anti_scale_alike t ht)
    exact anti_shell K hK a b c d 1 1 t t (by norm_num) (by norm_num) hp hp ha hb hc hSum H hFull
      (by simpa using h0) (by simpa using h1) h2 h3
  | ac H =>
    apply covers_mono_scale K hK hz _ _ (by positivity) (anti_scale_mixed t ht)
    exact anti_shell K hK a c b d 1 t 1 t (by norm_num) hp (by norm_num) hp ha hc hb
      (by simpa [add_assoc,add_comm,add_left_comm] using hSum) H (fun p hp => by specialize hFull p hp; tauto)
      (by simpa using h0) h2 (by simpa using h1) h3
  | ad H =>
    apply covers_mono_scale K hK hz _ _ (by positivity) (anti_scale_mixed t ht)
    exact anti_shell K hK a d b c 1 t 1 t (by norm_num) hp (by norm_num) hp ha hd hb
      (by simpa [add_assoc,add_comm,add_left_comm] using hSum) H (fun p hp => by specialize hFull p hp; tauto)
      (by simpa using h0) h3 (by simpa using h1) h2
  | bc H =>
    apply covers_mono_scale K hK hz _ _ (by positivity) (anti_scale_mixed t ht)
    exact anti_shell K hK b c a d 1 t 1 t (by norm_num) hp (by norm_num) hp hb hc ha
      (by simpa [add_assoc,add_comm,add_left_comm] using hSum) H (fun p hp => by specialize hFull p hp; tauto)
      (by simpa using h1) h2 (by simpa using h0) h3
  | bd H =>
    apply covers_mono_scale K hK hz _ _ (by positivity) (anti_scale_mixed t ht)
    exact anti_shell K hK b d a c 1 t 1 t (by norm_num) hp (by norm_num) hp hb hd ha
      (by simpa [add_assoc,add_comm,add_left_comm] using hSum) H (fun p hp => by specialize hFull p hp; tauto)
      (by simpa using h1) h3 (by simpa using h0) h2
  | acd H => exact one_short_triangle K hK a c d t ht H ha hc hd h0 h2 h3
  | bcd H => exact one_short_triangle K hK b c d t ht H hb hc hd h1 h2 h3
  | abc H => exact two_short_triangle K hK a b c t ht H ha hb hc h0 h1 h2
  | abd H => exact two_short_triangle K hK a b d t ht H ha hb hd h0 h1 h3

#print axioms weighted_quad_cover
end OSP.CSS53
