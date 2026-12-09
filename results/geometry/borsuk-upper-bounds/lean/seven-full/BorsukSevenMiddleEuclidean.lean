import BorsukSevenPlacedContact
import BorsukSevenContactNormal
import BorsukSevenTwoAxes

open scoped BigOperators InnerProductSpace
namespace OSP.Borsuk

theorem borsuk_seven_middle_contacts {A : Set E7} {p : Fin 7 → E7} {w : Fin 7 → ℝ} {r : ℝ}
    (hA : ∀ x ∈ A, ∀ y ∈ A, ‖x-y‖^2≤1)
    (hball : ∀ x∈A, ‖x‖^2≤r^2)
    (hrMin : 651/1000≤r) (hrMax : r^2≤3/7)
    (hpA : ∀ j, p j∈A) (hp : ∀ j, ‖p j‖=r)
    (ha : AffineIndependent ℝ p) (hw : ∀ j, 0≤w j) (hW : ∑ j,w j=1)
    (hc : ∑ j,w j • p j=0) (hmax : ∀ j, w j≤w 0) :
    StrictCover (fun x y : A => ‖x.1-y.1‖^2) 44 := by
  classical
  have hr : 0<r := by linarith
  obtain ⟨e,he,heq,heort⟩ := seven_contact_normal ha hW hc
  let f : E7 := r⁻¹ • p 0
  have hf : ‖f‖=1 := by
    simp [f,norm_smul,Real.norm_eq_abs,abs_of_pos hr,hp,hr.ne']
  have hfe : ⟪f,e⟫_ℝ = 0 := by simp [f,real_inner_smul_left,heort]
  obtain ⟨B,hB0,hB1⟩ := seven_two_axes hf he hfe
  let T (x : E7) : Fin 7 → ℝ := fun k => B.repr x k
  have hEn (x : E7) : energy (T x)=‖x‖^2 := by
    rw [← B.repr.norm_map x,EuclideanSpace.real_norm_sq_eq]
    rfl
  have hDist (x y : E7) : sqDistance (T x) (T y)=‖x-y‖^2 := by
    rw [← hEn (x-y)]
    unfold sqDistance energy
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    simp [T,PiLp.sub_apply]
  have hFr : p 0=r • f := by simp [f,smul_smul,hr.ne']
  have hPol (k : Fin 7) : T (p 0) k = if k=0 then r else 0 := by
    rw [hFr,← hB0]
    simp only [T, map_smul, B.repr_self,PiLp.smul_apply,smul_eq_mul,EuclideanSpace.single_apply]
    by_cases hk : k=0
    · subst k; simp
    · simp [hk,Ne.symm hk]
  have hNormal (j : Fin 7) : T (p j) 1=0 := by
    rw [show T (p j) 1=B.repr (p j) 1 from rfl,B.repr_apply_apply,hB1,real_inner_comm]
    exact heort j
  have hSpan (z : Fin 7 → ℝ) (hz : z 1=0) :
      ∃ a : Fin 7 → ℝ, z=(fun k => ∑ j,a j*T (p j) k) := by
    let u : E7 := B.repr.symm (WithLp.toLp 2 z)
    have hu (k : Fin 7) : T u k=z k := by simp [T,u]
    let V := Submodule.span ℝ (Set.range p)
    have hinner : ⟪e,u⟫_ℝ = 0 := by
      rw [←hB1,←B.repr_apply_apply]
      exact (hu 1).trans hz
    have huv : u∈V := by
      have hut : u∈(ℝ ∙ e : Submodule ℝ E7)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hinner
      have hh : Vᗮ = ℝ ∙ e := heq
      rw [←hh,Submodule.orthogonal_orthogonal] at hut
      exact hut
    obtain ⟨a,hla⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp huv
    use a
    funext k
    rw [←hu k]
    change (B.repr u) k=∑ j,a j*(B.repr (p j)) k
    rw [←hla,map_sum]
    simp [WithLp.ofLp_sum, Finset.sum_apply,PiLp.smul_apply,smul_eq_mul]
  let Y : Set (Fin 7 → ℝ) := T '' A
  have hY : Normalized Y := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [hDist]
    exact hA x hx y hy
  have hYball : ∀ x∈Y, energy x≤r^2 := by
    rintro _ ⟨x,hx,rfl⟩; rw [hEn]; exact hball x hx
  have hcY (k : Fin 7) : (∑ j,w j*T (p j) k)=0 := by
    have h := congrArg (fun x : E7 => B.repr x k) hc
    simpa [T,map_sum,WithLp.ofLp_sum, Finset.sum_apply,PiLp.smul_apply,smul_eq_mul] using h
  have hC := seven_placed_contact_cover hY hYball hrMin hrMax
    (p:=fun j => T (p j)) (fun j => ⟨p j,hpA j,rfl⟩) (fun j => by rw [hEn,hp])
    hNormal hPol hSpan hw hW hcY hmax
  obtain ⟨k,hk,t,q,hq,ht⟩ := hC
  let C (x : A) : Y := ⟨T x.1,⟨x.1,x.2,rfl⟩⟩
  refine ⟨k,hk,fun x => t (C x),q,hq,?_⟩
  intro x y hxy
  change ‖x.1-y.1‖^2≤q
  rw [←hDist]
  exact ht (C x) (C y) hxy

#print axioms borsuk_seven_middle_contacts

/-- The centered seven-contact middle band, without choosing the pole in the statement. -/
theorem borsuk_seven_middle_seven_contacts {A : Set E7} {p : Fin 7 → E7} {w : Fin 7 → ℝ} {r : ℝ}
    (hA : ∀ x ∈ A, ∀ y ∈ A, ‖x-y‖^2≤1)
    (hball : ∀ x∈A, ‖x‖^2≤r^2)
    (hrMin : 651/1000≤r) (hrMax : r^2≤3/7)
    (hpA : ∀ j, p j∈A) (hp : ∀ j, ‖p j‖=r)
    (ha : AffineIndependent ℝ p) (hw : ∀ j, 0≤w j) (hW : ∑ j,w j=1)
    (hc : ∑ j,w j • p j=0) :
    StrictCover (fun x y : A => ‖x.1-y.1‖^2) 44 := by
  classical
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ w (Finset.univ_nonempty : (Finset.univ : Finset (Fin 7)).Nonempty)
  let σ : Fin 7 ≃ Fin 7 := Equiv.swap 0 i
  refine borsuk_seven_middle_contacts hA hball hrMin hrMax
    (p:=p ∘ σ) (w:=w ∘ σ) (fun j => hpA (σ j)) (fun j => hp (σ j))
    (ha.comp_embedding σ.toEmbedding) (fun j => hw (σ j)) ?_ ?_ ?_
  · simpa [Function.comp_def,σ.sum_comp w] using hW
  · simpa [Function.comp_def,σ.sum_comp (fun j => w j • p j)] using hc
  · intro j
    change w (σ j) ≤ w (σ 0)
    rw [show σ 0=i by simp [σ]]
    exact hi _ (Finset.mem_univ _)

#print axioms borsuk_seven_middle_seven_contacts
end OSP.Borsuk
