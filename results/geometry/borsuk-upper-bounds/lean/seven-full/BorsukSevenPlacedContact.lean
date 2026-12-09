import BorsukSevenMiddleContactChart

open scoped BigOperators
namespace OSP.Borsuk

theorem seven_placed_contact_cover {A : Set (Fin 7 → ℝ)}
    {p : Fin 7 → Fin 7 → ℝ} {w : Fin 7 → ℝ} {r : ℝ}
    (hA : Normalized A) (hball : ∀ x∈A, energy x≤r^2)
    (hmin : 651/1000≤r) (hmax : r^2≤3/7)
    (hpA : ∀ j, p j∈A) (hp : ∀ j, energy (p j)=r^2)
    (hnormal : ∀ j, p j 1=0)
    (hpole : ∀ k, p 0 k = if k=0 then r else 0)
    (hspan : ∀ z : Fin 7 → ℝ, z 1=0 → ∃ a : Fin 7 → ℝ, z=(fun k => ∑ j,a j*p j k))
    (hw : ∀ j, 0≤w j) (hW : ∑ j,w j=1) (hc : ∀ k, (∑ j,w j*p j k)=0)
    (hpmax : ∀ j, w j≤w 0) :
    StrictCover (fun x y : A => sqDistance x.1 y.1) 44 := by
  classical
  have hr : 0<r := by linarith
  let b := (1-2*r^2)/(2*r)
  have hb0 : 0≤b := div_nonneg (by linarith only [hmax]) (by positivity)
  have hbEq : 2*r*b = 1-2*r^2 := by dsimp [b]; field_simp [hr.ne']
  have hb1 : b≤1171/10000 := by
    have h₀ : (651/1000:ℝ)^2≤r^2 := (sq_le_sq₀ (by norm_num) hr.le).2 hmin
    apply (div_le_iff₀ (by positivity : 0<2*r)).2
    linarith only [h₀,hmin]
  have hb2 : b^2<r^2 := (sq_lt_sq₀ hb0 hr.le).2 (by linarith only [hmin,hb1])
  let B := Real.sqrt (r^2-b^2)
  have hB0 : 0<B := Real.sqrt_pos.2 (sub_pos.mpr hb2)
  have hBEq : B^2+b^2=r^2 := by
    dsimp [B]
    rw [Real.sq_sqrt (sub_nonneg.mpr hb2.le)]
    ring
  have hsum (x : Fin 7 → ℝ) : energy (fun i : Fin 6 => x i.succ) + (x 0)^2 = energy x := by
    unfold energy
    rw [show (∑ i : Fin 7,(x i)^2) = (x 0)^2 + ∑ i : Fin 6,(x i.succ)^2 from Fin.sum_univ_succ _]
    ring
  have hdot (x : Fin 7 → ℝ) : coordinatesDot x (p 0)=r*x 0 := by
    unfold coordinatesDot
    simp_rw [hpole, mul_ite,mul_zero]
    rw [Finset.sum_ite_eq' _ _]
    simp [mul_comm]
  let C : SevenMidChart A :=
    { r := r, b := b, B := B, az := fun x i => x.1 i.succ, height := fun x => x.1 0,
      minR := hmin, maxR := hmax, b0 := hb0, b1 := hb1, B0 := hB0,
      bEq := hbEq, BEq := hBEq,
      ball := fun x => (hsum x.1).trans_le (hball x.1 x.2),
      lens := fun x => by
        rw [hsum]
        have h := hA x.1 x.2 (p 0) (hpA 0)
        rw [sqDistance_split, hp 0, hdot] at h
        linarith only [h] }
  have he (j : Fin 7) : coordinatesDot (fun k => if k=1 then 1 else 0) (p j)=0 := by
    unfold coordinatesDot
    simp_rw [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' _ _]
    simp [hnormal]
  have H := C.cover_of_contact_projection hw hW hc hp (fun j k => hA (p j) (hpA j) (p k) (hpA k)) hpmax he
  have hP : StrictCover C.dist 44 := by
    apply H
    intro t
    let x := t.1
    let z : Fin 7 → ℝ := fun k => if k=0 ∨ k=1 then 0 else x k
    have hz0 : z 0=0 := by simp [z]
    have hz1 : z 1=0 := by simp [z]
    obtain ⟨a,ha⟩ := hspan z hz1
    refine ⟨x,z,a,x 1,(hsum x).symm,(fun j => hA x t.2 (p j) (hpA j)),?_,ha,?_,?_⟩
    · intro k
      rw [hpole]
      by_cases hk : k=0
      · subst k
        change x 0 = x 0/r * (if (0:Fin 7)=0 then r else 0) +
          x 1 * (if (0:Fin 7)=1 then 1 else 0) + z 0
        norm_num [hz0,hr.ne']
      by_cases hk' : k=1 <;> simp [hk,hk',z,C,x]
    · rw [hdot z,hz0,mul_zero]
    · change energy z=∑ j ∈ tails 0,(x j.succ)^2
      unfold energy
      rw [Fin.sum_univ_succ,hz0]
      simp only [zero_pow (by decide : (2:ℕ)≠0),zero_add]
      unfold tails
      apply Eq.symm
      calc
        (∑ j ∈ (Finset.univ : Finset (Fin 6)).erase 0,(x j.succ)^2) =
            ∑ j ∈ (Finset.univ : Finset (Fin 6)).erase 0,(z j.succ)^2 := by
              apply Finset.sum_congr rfl
              intro j hj
              have h1 : j.succ≠(1:Fin 7) := by
                intro hh
                exact (Finset.mem_erase.mp hj).1 (Fin.succ_inj.mp (show j.succ=(0:Fin 6).succ from hh))
              simp [z,Fin.succ_ne_zero,h1]
        _ = ∑ j : Fin 6,(z j.succ)^2 := by
              have hh := Finset.sum_erase_add Finset.univ (fun j : Fin 6 => (z j.succ)^2) (Finset.mem_univ (0:Fin 6))
              simpa only [show (0:Fin 6).succ=(1:Fin 7) from rfl,hz1,zero_pow (by decide : (2:ℕ)≠0),add_zero] using hh
  convert hP using 1
  funext x y
  unfold SevenMidChart.dist
  change sqDistance x.1 y.1 =
    sqDistance (fun j : Fin 6 => x.1 j.succ) (fun j : Fin 6 => y.1 j.succ) + (x.1 0-y.1 0)^2
  unfold sqDistance
  rw [Fin.sum_univ_succ,add_comm]

#print axioms seven_placed_contact_cover
end OSP.Borsuk
