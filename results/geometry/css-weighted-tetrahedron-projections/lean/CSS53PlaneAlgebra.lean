import CSS53ExactCounterexample
namespace OSP.CSS53
open scoped BigOperators

def cross (a b : Plane) : ℝ := a.1*b.2-a.2*b.1

lemma cross_self (a : Plane) : cross a a=0 := by unfold cross; ring
lemma cross_neg_swap (a b : Plane) : cross a b= -cross b a := by unfold cross; ring
lemma cross_add_l (a b c : Plane) : cross (a+b) c=cross a c+cross b c := by unfold cross; simp; ring
lemma cross_add_r (a b c : Plane) : cross a (b+c)=cross a b+cross a c := by unfold cross; simp; ring
lemma cross_smul_l (s : ℝ) (a b : Plane) : cross (s • a) b=s*cross a b := by
  simp [cross,smul_eq_mul]; ring
lemma cross_smul_r (s : ℝ) (a b : Plane) : cross a (s • b)=s*cross a b := by
  simp [cross,smul_eq_mul]; ring

lemma cross_coords (a b x : Plane) (h : cross a b≠0) :
    x = (cross x b/cross a b) • a + (cross a x/cross a b) • b := by
  ext
  · change x.1 = (cross x b/cross a b)*a.1+(cross a x/cross a b)*b.1
    field_simp [h]
    unfold cross
    ring
  · change x.2 = (cross x b/cross a b)*a.2+(cross a x/cross a b)*b.2
    field_simp [h]
    unfold cross
    ring

lemma cross_parallel (a b : Plane) (ha : a≠0) (h : cross a b=0) :
    ∃ k : ℝ, b=k • a := by
  by_cases hf : a.1=0
  · have hs : a.2≠0 := fun hh => ha (Prod.ext hf hh)
    refine ⟨b.2/a.2,?_⟩
    have h0 : b.1=0 := by
      have hz : a.2*b.1=0 := by simpa [cross,hf] using h
      exact (mul_eq_zero.mp hz).resolve_left hs
    ext <;> simp [smul_eq_mul,hf,h0,hs]
  · refine ⟨b.1/a.1,?_⟩
    ext
    · change b.1 = (b.1/a.1)*a.1
      field_simp
    · change b.2 = (b.1/a.1)*a.2
      field_simp
      unfold cross at h
      nlinarith only [h]

def crossLinear (a : Plane) : Plane →ₗ[ℝ] ℝ where
  toFun b := cross a b
  map_add' := cross_add_r a
  map_smul' c x := cross_smul_r c a x

lemma cross_nonzero_of_span {ι : Type*} (q : ι→Plane)
    (h : Submodule.span ℝ (Set.range q)=⊤) (a : Plane) (ha : a≠0) :
    ∃ i, cross a (q i)≠0 := by
  by_contra! H
  have hs : Submodule.span ℝ (Set.range q) ≤ (crossLinear a).ker :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact H i)
  rw [h] at hs
  apply ha
  have h1 : cross a (1,0)=0 := hs (Submodule.mem_top : (1,0)∈(⊤ : Submodule ℝ Plane))
  have h2 : cross a (0,1)=0 := hs (Submodule.mem_top : (0,1)∈(⊤ : Submodule ℝ Plane))
  exact Prod.ext (by simpa [cross] using h2) (by simpa [cross] using h1)

lemma span_tri_of_cross (q : Fin 3→Plane) (hc : cross (q 0) (q 1)≠0) :
    Submodule.span ℝ (Set.range q)=⊤ := by
  apply top_unique
  intro x _
  rw [cross_coords (q 0) (q 1) x hc]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 0)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 1)))

def Anti (a b : Plane) : Prop := ∃ k : ℝ, 0<k ∧ a≠0 ∧ b=-(k) • a

lemma anti_swap {a b : Plane} (h : Anti a b) : Anti b a := by
  obtain ⟨k,hk,ha,rfl⟩ := h
  refine ⟨k⁻¹,inv_pos.mpr hk,?_,?_⟩
  · exact smul_ne_zero (neg_ne_zero.mpr hk.ne') ha
  · rw [smul_smul,neg_mul_neg,inv_mul_cancel₀ hk.ne',one_smul]

def PosTri (a b c : Plane) : Prop :=
  cross a b≠0 ∧ ∃ u v w : ℝ, 0<u ∧ 0<v ∧ 0<w ∧ u•a+v•b+w•c=0

def LongOK (a b c : Plane) : Prop :=
  PosTri a b c ∧ ∃ f : Plane →ₗ[ℝ] ℝ, f a=1 ∧ f b=1 ∧ f c≤ -1

noncomputable def shortFunctional (a b : Plane) : Plane →ₗ[ℝ] ℝ where
  toFun x := (cross x b + cross a x)/cross a b
  map_add' x y := by rw [cross_add_l,cross_add_r]; ring
  map_smul' t x := by rw [cross_smul_l,cross_smul_r]; change _ = t * _; ring

lemma long_direction (a b c : Plane) (hc : cross a b≠0) (u v : ℝ)
    (hu : u≤0) (hv : v≤0) (h : u+v≤ -1) (he : c=u•a+v•b) :
    Anti a c ∨ Anti b c ∨ LongOK a b c := by
  have ha : a≠0 := by intro hx; simp [hx,cross] at hc
  have hb : b≠0 := by intro hx; simp [hx,cross] at hc
  by_cases hu0 : u=0
  · right; left
    exact ⟨-v,by linarith only [h,hu0],hb,by simpa [hu0] using he⟩
  by_cases hv0 : v=0
  · left
    exact ⟨-u,by linarith only [h,hv0],ha,by simpa [hv0] using he⟩
  right; right
  refine ⟨⟨hc,-u,-v,1,by linarith [lt_of_le_of_ne hu hu0],by linarith [lt_of_le_of_ne hv hv0],by norm_num,?_⟩,
    shortFunctional a b,?_,?_,?_⟩
  · rw [he,one_smul]
    ext <;> simp [smul_eq_mul] <;> ring
  · simp [shortFunctional,cross_self,hc]
  · simp [shortFunctional,cross_self,hc]
  · have h1 : shortFunctional a b a=1 := by simp [shortFunctional,cross_self,hc]
    have h2 : shortFunctional a b b=1 := by simp [shortFunctional,cross_self,hc]
    rw [he,map_add,map_smul,map_smul,h1,h2]
    simpa [smul_eq_mul] using h

#print axioms long_direction
end OSP.CSS53
