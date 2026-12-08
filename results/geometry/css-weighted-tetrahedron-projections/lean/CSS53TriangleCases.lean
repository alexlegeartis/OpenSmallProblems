import CSS53TriangleCover
import CSS53PlaneAlgebra
namespace OSP.CSS53
open scoped BigOperators

lemma posTri_uses_int (a b c : Plane) (H : PosTri a b c)
    (ha : a∈planeLattice) (hb : b∈planeLattice) (hc : c∈planeLattice) :
    ∃ A : Fin 3→ℕ, (∀ i,0<A i) ∧ ∑ i,(A i:ℝ) • (![a,b,c] : Fin 3→Plane) i=0 := by
  have hl (i : Fin 3) : (![a,b,c] : Fin 3→Plane) i∈planeLattice := by
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  obtain ⟨hx,u,v,w,hu,hv,hw,he⟩ := H
  exact plane_positive_integer_relation _ hl (span_tri_of_cross _ hx) ![u,v,w] (by
    intro i; fin_cases i
    · exact hu
    · exact hv
    · exact hw) (by rw [Fin.sum_univ_three]; exact he)

lemma triangle_in (K : Set Plane) (hK : Convex ℝ K) (q : Fin 3→Plane) (w : Fin 3→ℝ)
    (h : ∀ i,w i • q i∈K) : triWeighted q w ⊆ K := convexHull_min (by rintro _ ⟨i,rfl⟩; exact h i) hK

lemma one_short_triangle (K : Set Plane) (hK : Convex ℝ K) (a b c : Plane) (t : ℝ)
    (ht : 1≤t) (H : PosTri a b c) (ha : a∈planeLattice) (hb : b∈planeLattice)
    (hc : c∈planeLattice) (h1 : a∈K) (h2 : t•b∈K) (h3 : t•c∈K) :
    CoversAt K (threshold t) := by
  let q : Fin 3→Plane := ![a,b,c]
  let w : Fin 3→ℝ := ![1,t,t]
  have hw (i : Fin 3) : 0<w i := by fin_cases i <;> simp [w] <;> linarith
  obtain ⟨A,hA,hr⟩ := posTri_uses_int a b c H ha hb hc
  have hQ (i : Fin 3) : q i∈planeLattice := by fin_cases i <;> simp [q,ha,hb,hc]
  obtain ⟨hB,hS⟩ := baryNat_basic A w hA hw
  have hc' : CoversAt (triWeighted q w) (threshold t) := by
    apply triangle_cover_at q w A hQ (span_tri_of_cross q H.1) hw hA hr
    rw [Fin.sum_univ_three]
    rw [Fin.sum_univ_three] at hS
    change ((1:ℝ)⁻¹*(1-baryNat A w 0)+t⁻¹*(1-baryNat A w 1)+t⁻¹*(1-baryNat A w 2))/2≤threshold t
    have ht0 : 0<t := by linarith
    have hh : (1/t:ℝ)≤1 := (div_le_one ht0).2 (by linarith)
    have hk : (1/t:ℝ)≤2/(1+t) := (div_le_div_iff₀ ht0 (by positivity)).2 (by linarith)
    have H' := mul_nonneg (sub_nonneg.mpr hh) (hB 0)
    have E := congrArg (t⁻¹ * ·) hS
    simp only [one_div] at hh hk H'
    unfold threshold
    simp only [inv_one,one_mul]
    have hk' : t⁻¹ ≤ 2*(1/(1+t)) := by simpa [div_eq_mul_inv] using hk
    nlinarith only [H',E,hk']
  have hs : triWeighted q w⊆K := triangle_in K hK q w (by
    intro i; fin_cases i
    · simpa [q,w] using h1
    · exact h2
    · exact h3)
  intro x
  obtain ⟨z,hz,p,hp,he⟩ := hc' x
  exact ⟨z,hz,p,hs hp,he⟩

lemma two_short_triangle (K : Set Plane) (hK : Convex ℝ K) (a b c : Plane) (t : ℝ)
    (ht : 1≤t) (H : LongOK a b c) (ha : a∈planeLattice) (hb : b∈planeLattice)
    (hc : c∈planeLattice) (h1 : a∈K) (h2 : b∈K) (h3 : t•c∈K) :
    CoversAt K (threshold t) := by
  let q : Fin 3→Plane := ![a,b,c]
  let w : Fin 3→ℝ := ![1,1,t]
  have hw (i : Fin 3) : 0<w i := by fin_cases i <;> simp [w] <;> linarith
  obtain ⟨A,hA,hr⟩ := posTri_uses_int a b c H.1 ha hb hc
  have hQ (i : Fin 3) : q i∈planeLattice := by fin_cases i <;> simp [q,ha,hb,hc]
  obtain ⟨hB,hS⟩ := baryNat_basic A w hA hw
  obtain ⟨f,hfa,hfb,hfc⟩ := H.2
  set b₀ := baryNat A w 0
  set b₁ := baryNat A w 1
  set b₂ := baryNat A w 2
  have hS' : b₀+b₁+b₂=1 := by simpa [Fin.sum_univ_three] using hS
  have hb₂ : 0≤b₂ := hB 2
  have he : b₀+b₁+b₂*t*f c=0 := by
    have hh := congrArg f (baryNat_relation q A w hw hr)
    rw [Fin.sum_univ_three] at hh
    simp only [map_add,map_smul,map_zero] at hh
    change b₀*(1*f a)+b₁*(1*f b)+b₂*(t*f c)=0 at hh
    rw [hfa,hfb] at hh
    linarith
  have hmax : b₂≤1/(1+t) := by
    apply (le_div_iff₀ (by positivity : 0<1+t)).2
    have hm := mul_le_mul_of_nonneg_left hfc (show 0≤b₂*t by positivity)
    nlinarith only [hm,he,hS']
  have hc' : CoversAt (triWeighted q w) (threshold t) := by
    apply triangle_cover_at q w A hQ (span_tri_of_cross q H.1.1) hw hA hr
    rw [Fin.sum_univ_three]
    change ((1:ℝ)⁻¹*(1-b₀)+(1:ℝ)⁻¹*(1-b₁)+t⁻¹*(1-b₂))/2≤threshold t
    have hi : t⁻¹≤1 := inv_le_one_of_one_le₀ ht
    have hm := mul_le_mul_of_nonneg_right hmax (show 0≤1-t⁻¹ by linarith)
    have H : (1+t)⁻¹*(1-t⁻¹)+t⁻¹=2*(1+t)⁻¹ := by field_simp; ring
    simp only [one_div] at hm
    have hb : (1-t⁻¹)*b₂+t⁻¹ ≤ 2*(1+t)⁻¹ := by nlinarith only [hm,H]
    unfold threshold
    simp only [inv_one,one_mul,one_div]
    nlinarith only [hb,hS']
  have hs : triWeighted q w⊆K := triangle_in K hK q w (by
    intro i; fin_cases i
    · simpa [q,w] using h1
    · simpa [q,w] using h2
    · exact h3)
  intro x
  obtain ⟨z,hz,p,hp,he⟩ := hc' x
  exact ⟨z,hz,p,hs hp,he⟩

#print axioms one_short_triangle
#print axioms two_short_triangle
end OSP.CSS53
