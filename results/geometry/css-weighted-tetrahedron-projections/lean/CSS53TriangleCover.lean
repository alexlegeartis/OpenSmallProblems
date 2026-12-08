import CSS53ExactCounterexample
import CSSRaySpan
namespace OSP.CSS53
open OSP.CSS
open scoped BigOperators

def planeToVec : Plane ≃ₗ[ℝ] (Fin 2→ℝ) where
  toFun x := ![x.1,x.2]
  invFun x := (x 0,x 1)
  left_inv := by rintro ⟨a,b⟩; rfl
  right_inv := by intro x; ext j; fin_cases j <;> rfl
  map_add' := by rintro ⟨a,b⟩ ⟨u,v⟩; ext j; fin_cases j <;> rfl
  map_smul' := by rintro a ⟨u,v⟩; ext j; fin_cases j <;> rfl

theorem plane_positive_integer_relation (q : Fin 3 → Plane)
    (hq : ∀ i, q i∈planeLattice) (hspan : Submodule.span ℝ (Set.range q)=⊤)
    (u : Fin 3→ℝ) (hu : ∀ i,0<u i) (hr : ∑ i,u i • q i=0) :
    ∃ A : Fin 3→ℕ, (∀ i,0<A i) ∧ ∑ i,(A i:ℝ) • q i=0 := by
  choose z hz using hq
  let p : Fin 3→Fin 2→ℤ := fun i => ![(z i).1,(z i).2]
  have hp (i : Fin 3) : rayReal p i=planeToVec (q i) := by
    rw [←hz i]
    ext j
    fin_cases j <;> rfl
  have hs : Submodule.span ℝ (Set.range (rayReal p))=⊤ := by
    rw [show rayReal p = planeToVec ∘ q from funext hp,Set.range_comp]
    change Submodule.span ℝ (planeToVec.toLinearMap '' Set.range q)=⊤
    rw [←Submodule.map_span,hspan,Submodule.map_top,
      LinearMap.range_eq_top.mpr planeToVec.surjective]
  have he : ∑ i,u i • rayReal p i=0 := by
    simp only [hp,←map_smul,←map_sum,hr,map_zero]
  obtain ⟨A,hA,hrel⟩ := positive_integer_relation_of_span p hs u hu he
  refine ⟨A,hA,planeToVec.injective ?_⟩
  simpa only [hp,←map_smul,←map_sum,map_zero] using hrel

def triWeighted (q : Fin 3→Plane) (w : Fin 3→ℝ) : Set Plane :=
    convexHull ℝ (Set.range (fun i => w i • q i))

def CoversAt (S : Set Plane) (a : ℝ) : Prop :=
    ∀ x : Plane, ∃ z∈planeLattice, ∃ y∈S, x=z+a•y

noncomputable def baryNat (A : Fin 3→ℕ) (w : Fin 3→ℝ) (i : Fin 3) : ℝ :=
    ((A i:ℝ)*(w i)⁻¹)/(∑ j, (A j:ℝ)*(w j)⁻¹)

lemma baryNat_basic (A : Fin 3→ℕ) (w : Fin 3→ℝ)
    (hA : ∀ i,0<A i) (hw : ∀ i,0<w i) :
    (∀ i,0≤baryNat A w i) ∧ ∑ i,baryNat A w i=1 := by
  have hPos (i : Fin 3) : 0 < (A i:ℝ)*(w i)⁻¹ := by
    exact mul_pos (by exact_mod_cast hA i) (inv_pos.mpr (hw i))
  have hD : 0<∑ j,(A j:ℝ)*(w j)⁻¹ := Finset.sum_pos
    (fun i _ => hPos i) Finset.univ_nonempty
  exact ⟨fun i=>div_nonneg (hPos i).le hD.le, by unfold baryNat; rw [←Finset.sum_div,div_self hD.ne']⟩

lemma baryNat_relation (q : Fin 3→Plane) (A : Fin 3→ℕ) (w : Fin 3→ℝ)
    (hw : ∀ i,0<w i) (hr : ∑ i,(A i:ℝ) • q i=0) :
    ∑ i,baryNat A w i • (w i • q i)=0 := by
  let D := ∑ j,(A j:ℝ)*(w j)⁻¹
  have e (i : Fin 3) : baryNat A w i • (w i • q i)
      = D⁻¹ • ((A i:ℝ) • q i) := by
    rw [smul_smul,smul_smul]
    congr 1
    unfold baryNat
    change (A i:ℝ)*(w i)⁻¹/D*w i = D⁻¹*(A i:ℝ)
    have hh := (inv_mul_cancel₀ (hw i).ne' : (w i)⁻¹*w i=1)
    calc
      _ = ((w i)⁻¹*w i)*(D⁻¹*(A i:ℝ)) := by ring
      _ = _ := by rw [hh,one_mul]
  simp only [e,←Finset.smul_sum,hr,smul_zero]

theorem triangle_cover_at (q : Fin 3→Plane) (w : Fin 3→ℝ) (A : Fin 3→ℕ)
    (hq : ∀ i,q i∈planeLattice) (hspan : Submodule.span ℝ (Set.range q)=⊤)
    (hw : ∀ i,0<w i) (hA : ∀ i,0<A i) (hr : ∑ i,(A i:ℝ) • q i=0) (B : ℝ)
    (hB : (∑ i,(w i)⁻¹*(1-baryNat A w i))/2≤B) :
    CoversAt (triWeighted q w) B := by
  let c := fun i => (w i)⁻¹
  have hc : ∀ i,0<c i := fun i => inv_pos.mpr (hw i)
  have he : radiusScale A c=(∑ i,(w i)⁻¹*(1-baryNat A w i))/2 :=
    radiusScale_eq_half_bary A c _ rfl
  have hscl : 0≤radiusScale A c := radiusScale_nonneg A c hA hc
  have hb : radiusScale A c ≤ B := he ▸ hB
  have ⟨hbn,hbs⟩ := baryNat_basic A w hA hw
  have h0 : (0:Plane)∈triWeighted q w := by
    rw [←baryNat_relation q A w hw hr]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => hbn i) hbs
      (fun i _ => subset_convexHull ℝ _ (Set.mem_range_self i))
  intro x
  obtain ⟨z,hz,y,hy,hxy⟩ := covers_from_positive_relation planeLattice q A c hq hA hc hspan hr x
  have hy' : y∈triWeighted q w := by simpa [triWeighted,c] using hy
  obtain ⟨p,hp,h⟩ := mass_scale (triWeighted q w) (convex_convexHull ℝ _) h0
    (fun _ : Unit => y) (fun _ => hy') (fun _ => radiusScale A c)
    (fun _ => hscl) B (by simpa using hb)
  exact ⟨z,hz,p,hp,by simpa [hxy] using congrArg (z+·) h.symm⟩

#print axioms triangle_cover_at
#print axioms plane_positive_integer_relation
end OSP.CSS53
