import MarcusCoherentRaw
import Mathlib.Analysis.InnerProductSpace.PiL2
namespace OSP.MarcusCoord
open OSP.MarcusAlignment OSP.MarcusCoherentRaw OSP.MarcusPacket OSP.MarcusMass OSP.MarcusLarge
open scoped InnerProductSpace
noncomputable section
local notation "ns" => Complex.normSq
local notation "V3" => EuclideanSpace ℂ (Fin 3)

def coord (a b c : ℂ) : V3 := WithLp.toLp 2 ![a,b,c]

theorem norm_coord (a b c : ℂ) : ‖coord a b c‖^2 = ns a+ns b+ns c := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [coord, Fin.sum_univ_succ,Complex.normSq_eq_norm_sq, add_assoc]

theorem coord_overlap (a b c d e f : ℂ) :
    overlap (coord a b c) (coord d e f) = ns (ip3 a b c d e f) := by
  rw [overlap,← Complex.normSq_eq_norm_sq,coord,coord,EuclideanSpace.inner_toLp_toLp]
  simp [dotProduct,Fin.sum_univ_succ,ip3,add_assoc]

def coherent (u v : ℂ) : V3 := coord (u*u) ((↑(Real.sqrt 2):ℂ)*u*v) (v*v)

theorem coherent_unit (u v : ℂ) (h : ns u+ns v=1) : ‖coherent u v‖=1 := by
  have K : ns (↑(Real.sqrt 2):ℂ)=2 := by rw [Complex.normSq_ofReal,← pow_two,Real.sq_sqrt (by norm_num)]
  have H := norm_coord (u*u) ((↑(Real.sqrt 2):ℂ)*u*v) (v*v)
  simp only [map_mul,K] at H
  have D : ‖coherent u v‖^2=1 := by
    change ‖coord (u*u) ((↑(Real.sqrt 2):ℂ)*u*v) (v*v)‖^2=1
    rw [H]
    linear_combination h*(ns u+ns v+1)
  nlinarith [norm_nonneg (coherent u v)]

variable {ι : Type*}

def packetRoot (a b : ι × Fin 2 → ℂ) (i : ι) : ℂ := ↑(Real.sqrt (mass a b i))
def packetVec (a b : ι × Fin 2 → ℂ) (i : ι) : V3 :=
  coord (pktA a i/packetRoot a b i) (pktB a b i/packetRoot a b i) (pktC b i/packetRoot a b i)

theorem root_sq (a b : ι × Fin 2 → ℂ) (i : ι) :
    ns (packetRoot a b i) = mass a b i := by
  have h : 0 ≤ mass a b i := by unfold mass; linarith [Complex.normSq_nonneg (gram a b (i,0) (i,1))]
  simp [packetRoot,Complex.normSq_ofReal,← pow_two,Real.sq_sqrt h]

theorem packet_unit (a b : ι × Fin 2 → ℂ) (i : ι)
    (hu : ∀ s, ns (a s)+ns (b s)=1) : ‖packetVec a b i‖=1 := by
  have hg : 0 < mass a b i := lt_of_lt_of_le (by norm_num) (mass_bounds a b i hu).1
  have T : ‖packetVec a b i‖^2=1 := by
    rw [packetVec,norm_coord]
    simp only [Complex.normSq_div,root_sq,← add_div,packet_raw_mass a b i hu,mass]
    exact div_self hg.ne'
  nlinarith [norm_nonneg (packetVec a b i)]

theorem coord_coherent_overlap (a b : ι × Fin 2 → ℂ) (i : ι) (u v : ℂ) :
    overlap (packetVec a b i) (coherent u v) =
      ns (ip3 (pktA a i) (pktB a b i) (pktC b i)
        (u*u) ((↑(Real.sqrt 2):ℂ)*u*v) (v*v))/mass a b i := by
  rw [packetVec,coherent,coord_overlap,← root_sq]
  rw [← Complex.normSq_div]
  congr 1
  unfold ip3
  ring

theorem packet_coherent_raw_bound (a b : ι × Fin 2 → ℂ) (i : ι)
    (hu : ∀ s, ns (a s)+ns (b s)=1) (u v : ℂ) (hv : ns u+ns v=1) :
    overlap (coherent u v) (packetVec a b i) - (1-mass a b i)/2 ≤
      (ns (ip (a (i,0)) (b (i,0)) u v)+ns (ip (a (i,1)) (b (i,1)) u v))/2 := by
  have hi (x y : V3) : overlap x y=overlap y x := by rw [overlap,overlap,norm_inner_symm (𝕜 := ℂ) y x]
  rw [hi,coord_coherent_overlap]
  have H := coherent_minus_half_loss_le_raw (a (i,0)) (b (i,0)) (a (i,1)) (b (i,1))
    u v (hu _) (hu _) hv
  simpa only [pktA,pktB,pktC,mass,gram,ip,Complex.normSq_eq_norm_sq] using H

theorem exists_packet_coherent (a b : ι × Fin 2 → ℂ) (i : ι)
    (hu : ∀ s, ns (a s)+ns (b s)=1) :
    ∃ (u v : ℂ), ns u+ns v=1 ∧
      OSP.MarcusProjective.dist (packetVec a b i) (coherent u v)^2 ≤ 1-mass a b i := by
  obtain ⟨u,v,hv,H⟩ := normalized_pair_coherent_deficit
    (a (i,0)) (b (i,0)) (a (i,1)) (b (i,1)) (hu _) (hu _)
  refine ⟨u,v,hv,?_⟩
  rw [dist_sq _ _ (packet_unit a b i hu) (coherent_unit u v hv),coord_coherent_overlap]
  have P := H.1.le.trans H.2
  simpa only [pktA,pktB,pktC,mass,gram,ip,Complex.normSq_eq_norm_sq] using P

theorem packets_aggregate_mass (s : Finset ι) (hs : s.Nonempty)
    (a b : ι × Fin 2 → ℂ) (hu : ∀ q, ns (a q)+ns (b q)=1)
    (w : V3) (hw : ‖w‖=1) (l : ℝ) (hl : 0 ≤ l)
    (hmean : mean s (fun i => overlap w (packetVec a b i))=l)
    (hdom : ∀ z, l*overlap z w ≤ mean s (fun i => overlap z (packetVec a b i))) :
    ∃ u v : ℂ, ns u+ns v=1 ∧
      l*max 0 (1-(Real.sqrt (1-l)+Real.sqrt (loss s (mass a b)))^2) - loss s (mass a b)/2 ≤
        mean s (fun i => (ns (ip (a (i,0)) (b (i,0)) u v)+ns (ip (a (i,1)) (b (i,1)) u v))/2) := by
  classical
  have h (i : ι) := exists_packet_coherent a b i hu
  choose u v huv hd using h
  let raw (i j : ι) := (ns (ip (a (i,0)) (b (i,0)) (u j) (v j))+
    ns (ip (a (i,1)) (b (i,1)) (u j) (v j)))/2
  obtain ⟨j,hj,H⟩ := aggregate_raw_mass s hs w (packetVec a b)
    (fun i => coherent (u i) (v i)) (mass a b) raw l hw
    (fun i => packet_unit a b i hu) (fun i => coherent_unit _ _ (huv i))
    (fun i _ => (by linarith [(mass_bounds a b i hu).1])) hl (fun i _ => hd i) hmean hdom
    (fun i _ j _ => packet_coherent_raw_bound a b i hu (u j) (v j) (huv j))
  exact ⟨u j,v j,huv j,H⟩

#print axioms packets_aggregate_mass
end
end OSP.MarcusCoord
