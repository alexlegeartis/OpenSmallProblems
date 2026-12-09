import BorsukSevenThinVertexEnergy
open scoped BigOperators
namespace OSP.Borsuk.ThinCertificate
open BorsukSevenWidthSimplex (centeredEnergy)

theorem center_weaken {x z : Fin 7 → ℝ} {tau tau0 : ℝ}
    (ht : tau≤tau0) (h : (1-tau)*energy x≤2*centeredEnergy z) :
    (1-tau0)*energy x≤2*centeredEnergy z :=
  le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left ht _) (Finset.sum_nonneg (fun _ _=>sq_nonneg _))) h

theorem thin_same_vertex_sound {g : ScalarGate} {p q tau0 : ℚ}
    {u s d tau : ℝ} {x : Fin 7 → ℝ} (i : Fin 6)
    (hcert : corners g p q q tau0 true false=true) (hτ : tau≤(tau0:ℝ)) (hτ₀ : (tau0:ℝ)<1)
    (hu : 0≤u) (huU : u≤(g.U:ℝ)) (hs : 0≤s-d)
    (hsU : s-d≤(1-(p:ℝ))*u/(q:ℝ))
    (hGram : (1-tau)*energy x≤2*centeredEnergy (thinProfile u s d i i)) :
    energy x<(g.target:ℝ) := by
  apply profile_centered_bound hτ₀ (center_weaken hτ hGram)
  rw [profile_energy_same]
  apply centered_rat_corners_sound (u:=u) (s:=s-d) (d:=0) hcert hu huU hs
  · simpa using hsU
  · norm_num
  · norm_num

theorem thin_distinct_center_sound {g : ScalarGate} {p qk qj tau0 : ℚ}
    {u s d tau : ℝ} {x : Fin 7 → ℝ} (i j : Fin 6) (hij : i≠j)
    (hcert : corners g p qk qj tau0 false false=true)
    (hτ : tau≤(tau0:ℝ)) (hτ₀ : (tau0:ℝ)<1)
    (hu : 0≤u) (huU : u≤(g.U:ℝ)) (hs : 0≤s)
    (hsU : s≤((1-(p:ℝ))*u+((g.A*(g.ell-p):ℚ):ℝ))/(qk:ℝ))
    (hd : 0≤d) (hdU : d≤((g.A*(g.ell-p)/qj:ℚ):ℝ))
    (hGram : (1-tau)*energy x≤2*centeredEnergy (thinProfile u s d i j)) :
    energy x<(g.target:ℝ) := by
  apply profile_centered_bound hτ₀ (center_weaken hτ hGram)
  rw [(profile_energy_distinct i j hij u s d).1]
  exact centered_rat_corners_sound hcert hu huU hs hsU hd hdU

theorem thin_distinct_inverse_sound {g : ScalarGate} {p qk qj tau0 : ℚ}
    {u s d tau : ℝ} {x : Fin 7 → ℝ} {G : Fin 7 → Fin 7 → ℝ} (i j : Fin 6) (hij : i≠j)
    (hcert : corners g p qk qj tau0 false true=true)
    (hτ0 : 0≤tau) (hτ : tau≤(tau0:ℝ)) (hτ₀ : (tau0:ℝ)<1)
    (hC : 0≤(1:ℝ)+(tau0:ℝ)^2/(1-(tau0:ℝ)))
    (hE : (qk:ℝ)≤(g.ell:ℝ)) (ha : 0<(qj:ℝ)) (hk : 1≤(((1-p)/qk:ℚ):ℝ))
    (hV : 0≤((g.A*(g.ell-p)/qk:ℚ):ℝ)) (hW : 0≤((g.A*(g.ell-p):ℚ):ℝ))
    (hu : 0≤u) (huU : u≤(g.U:ℝ)) (hs : 0≤s)
    (hsU : s≤((1-(p:ℝ))*u+((g.A*(g.ell-p):ℚ):ℝ))/(qk:ℝ))
    (hd : 0≤d) (hdU : d≤((g.A*(g.ell-p)/qj:ℚ):ℝ))
    (hGram : let z := thinProfile u s d i j
      energy x ≤ 2*((1+tau^2/(1-tau))*energy z-∑ a,∑ b,G a b*(z a*z b)))
    (hCross : let z := thinProfile u s d i j
      (-(∑ a,∑ b,G a b*(z a*z b)))≤
        2*max (s-u) 0*((g.ell:ℝ)-(qk:ℝ))*(u/(qj:ℝ)+((g.A*(g.ell-p):ℚ):ℝ)/(qj:ℝ)^2)) :
    energy x<(g.target:ℝ) := by
  let W : ℚ := g.A*(g.ell-p)
  let J : ℝ := 2*max (s-u) 0*((g.ell:ℝ)-(qk:ℝ))*(u/(qj:ℝ)+(W:ℝ)/(qj:ℝ)^2)
  have hc := second_rat_corners_sound hcert hC hE ha hk hV hW hu huU hs hsU hd hdU
  change secondR (2*(1+(tau0:ℝ)^2/(1-(tau0:ℝ)))) (4*((g.ell:ℝ)-(qk:ℝ)))
     (1/(qj:ℝ)) ((W:ℝ)/(qj:ℝ)^2) u s d < (g.target:ℝ) at hc
  have hce : 2*((1+(tau0:ℝ)^2/(1-(tau0:ℝ)))*rawR u s d+J) < (g.target:ℝ) := by
    unfold secondR at hc
    convert hc using 1
    unfold J
    ring
  dsimp only at hGram hCross
  rw [(profile_energy_distinct i j hij u s d).2] at hGram
  exact profile_inverse_bound hτ0 hτ hτ₀ (by unfold rawR; positivity)
    (by linarith only [hGram,show _ ≤ J from hCross]) hce

#print axioms thin_same_vertex_sound
#print axioms thin_distinct_center_sound
#print axioms thin_distinct_inverse_sound
end OSP.Borsuk.ThinCertificate
