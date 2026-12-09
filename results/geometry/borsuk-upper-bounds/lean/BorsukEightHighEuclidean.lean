import BorsukEightHighPlaced
import BorsukSevenContactNormal

open scoped BigOperators InnerProductSpace
namespace OSP.Borsuk

theorem seven_one_axis {e : E7} (he : ‖e‖=1) :
    ∃ B : OrthonormalBasis (Fin 7) ℝ E7, B 0=e := by
  let v : Fin 7 → E7 := fun _ => e
  let s : Set (Fin 7) := {0}
  have horth : Orthonormal ℝ (s.domRestrict v) := by
    refine (orthonormal_iff_ite).2 ?_
    intro i j
    have hi : i.val=0 := Set.mem_singleton_iff.mp i.property
    have hj : j.val=0 := Set.mem_singleton_iff.mp j.property
    have hij : i=j := Subtype.ext (hi.trans hj.symm)
    rw [hij, if_pos rfl]
    simp [Set.domRestrict, v, real_inner_self_eq_norm_sq, he]
  have hdim : Module.finrank ℝ E7=Fintype.card (Fin 7) := by simp [E7]
  obtain ⟨B,hB⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hdim
  exact ⟨B,by simpa [v] using hB 0 (by simp [s])⟩

theorem eight_contact_span_eq {p : Fin 8 → E7} {w : Fin 8 → ℝ}
    (hw : ∑ i,w i=1) (hc : ∑ i,w i • p i=0) :
    Submodule.span ℝ (Set.range p)=vectorSpan ℝ (Set.range p) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hm (j : Fin 8) : p i-p j ∈ vectorSpan ℝ (Set.range p) := by
      rw [vectorSpan_range_eq_span_range_vsub_right ℝ p j]
      exact Submodule.subset_span ⟨i,rfl⟩
    have he : (∑ j,w j • (p i-p j))=p i := by
      simp_rw [smul_sub]
      rw [Finset.sum_sub_distrib,← Finset.sum_smul,hw,hc,one_smul,sub_zero]
    rw [← he]
    apply Submodule.sum_mem
    intro j _
    exact Submodule.smul_mem _ _ (hm j)
  · rw [vectorSpan_range_eq_span_range_vsub_right ℝ p 0]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨i,rfl⟩) (Submodule.subset_span ⟨0,rfl⟩)

theorem borsuk_seven_high_contacts {A : Set E7} {p : Fin 8 → E7} {w : Fin 8 → ℝ} {r : ℝ}
    (hA : ∀ x ∈ A, ∀ y ∈ A, ‖x-y‖^2≤1)
    (hball : ∀ x∈A, ‖x‖^2≤r^2)
    (hrMin : 6576/10000≤r) (hrMax : r^2≤7/16)
    (hpA : ∀ j, p j∈A) (hp : ∀ j, ‖p j‖=r)
    (ha : AffineIndependent ℝ p) (hw : ∀ j, 0<w j) (hW : ∑ j,w j=1)
    (hc : ∑ j,w j • p j=0) (hmax : ∀ j, w j≤w 0) :
    StrictCover (fun x y : A => ‖x.1-y.1‖^2) 44 := by
  classical
  have hr : 0<r := by linarith
  let f : E7 := r⁻¹ • p 0
  have hf : ‖f‖=1 := by
    simp [f,norm_smul,Real.norm_eq_abs,abs_of_pos hr,hp,hr.ne']
  obtain ⟨B,hB0⟩ := seven_one_axis hf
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

  let V := Submodule.span ℝ (Set.range p)
  have hdim : Module.finrank ℝ V=7 := by
    dsimp [V]
    convert ha.finrank_vectorSpan (n:=7) (by decide) using 1
    exact congrArg (fun K : Submodule ℝ E7 => Module.finrank ℝ K) (eight_contact_span_eq hW hc)
  have hVtop : V=⊤ :=
    Submodule.eq_of_le_of_finrank_eq le_top (by rw [hdim,finrank_top]; simp [E7])
  have hSpan (z : Fin 7 → ℝ) :
      ∃ a : Fin 8 → ℝ, z=(fun k => ∑ j,a j*T (p j) k) := by
    let u : E7 := B.repr.symm (WithLp.toLp 2 z)
    have hu (k : Fin 7) : T u k=z k := by simp [T,u]
    have huv : u∈V := by rw [hVtop]; trivial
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
  have hC := eight_high_placed_contact_cover hY hYball hrMin hrMax
    (p:=fun j => T (p j)) (fun j => ⟨p j,hpA j,rfl⟩) (fun j => by rw [hEn,hp])
    hPol hSpan hw hW hcY hmax
  obtain ⟨k,hk,t,q,hq,ht⟩ := hC
  let C (x : A) : Y := ⟨T x.1,⟨x.1,x.2,rfl⟩⟩
  refine ⟨k,hk,fun x => t (C x),q,hq,?_⟩
  intro x y hxy
  change ‖x.1-y.1‖^2≤q
  rw [←hDist]
  exact ht (C x) (C y) hxy

theorem borsuk_seven_high_eight_contacts {A : Set E7} {p : Fin 8 → E7} {w : Fin 8 → ℝ} {r : ℝ}
    (hA : ∀ x ∈ A, ∀ y ∈ A, ‖x-y‖^2≤1)
    (hball : ∀ x∈A, ‖x‖^2≤r^2)
    (hrMin : 6576/10000≤r) (hrMax : r^2≤7/16)
    (hpA : ∀ j, p j∈A) (hp : ∀ j, ‖p j‖=r)
    (ha : AffineIndependent ℝ p) (hw : ∀ j, 0<w j) (hW : ∑ j,w j=1)
    (hc : ∑ j,w j • p j=0) :
    StrictCover (fun x y : A => ‖x.1-y.1‖^2) 44 := by
  classical
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ w (Finset.univ_nonempty : (Finset.univ : Finset (Fin 8)).Nonempty)
  let σ : Fin 8 ≃ Fin 8 := Equiv.swap 0 i
  refine borsuk_seven_high_contacts hA hball hrMin hrMax
    (p:=p ∘ σ) (w:=w ∘ σ) (fun j => hpA (σ j)) (fun j => hp (σ j))
    (ha.comp_embedding σ.toEmbedding) (fun j => hw (σ j)) ?_ ?_ ?_
  · simpa [Function.comp_def,σ.sum_comp w] using hW
  · simpa [Function.comp_def,σ.sum_comp (fun j => w j • p j)] using hc
  · intro j
    change w (σ j) ≤ w (σ 0)
    rw [show σ 0=i by simp [σ]]
    exact hi _ (Finset.mem_univ _)

#print axioms borsuk_seven_high_eight_contacts
end OSP.Borsuk
