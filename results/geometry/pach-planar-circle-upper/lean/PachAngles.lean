import PachCenter
import Mathlib.Algebra.Order.ToIntervalMod
namespace OSP.Pach
open Real Set
noncomputable section

lemma sin_pos_from_mod {x : ℝ} (hx : 0≤x) (hx' : x<2*π) (hs : 0<sin x) :
    0<x ∧ x<π := by
  constructor
  · by_contra! hn
    have ht : x=0 := by linarith
    simpa [ht] using hs
  · by_contra! hn
    have hz : 0≤x-π := by linarith
    by_cases he : x=π
    · simpa [he] using hs
    have hsin : 0<sin (x-π) := sin_pos_of_pos_of_lt_pi (sub_pos.mpr (lt_of_le_of_ne hn (Ne.symm he))) (by linarith)
    rw [sin_sub_pi] at hsin
    linarith

lemma mod_sin_sub (t x : ℝ) :
    sin (toIcoMod (show 0<2*π by positivity) t x-t) = sin (x-t) := by
  let hp : 0<2*π := by positivity
  let j := toIcoDiv hp t x
  have he := toIcoMod_add_toIcoDiv_zsmul hp t x
  have e : x-t = toIcoMod hp t x-t+(j:ℝ)*(2*π) := by
    rw [zsmul_eq_mul] at he
    dsimp [j]
    linarith
  rw [e, sin_add_int_mul_two_pi]

lemma mod_sin_left (t x u : ℝ) :
    sin (u-toIcoMod (show 0<2*π by positivity) t x) = sin (u-x) := by
  let hp : 0<2*π := by positivity
  let j := toIcoDiv hp t x
  have he := toIcoMod_add_toIcoDiv_zsmul hp t x
  have e : u-x = u-toIcoMod hp t x-(j:ℝ)*(2*π) := by
    rw [zsmul_eq_mul] at he
    dsimp [j]
    linarith
  rw [e, sin_sub_int_mul_two_pi]

lemma mod_sin (t x u : ℝ) :
    sin (toIcoMod (show 0<2*π by positivity) t x-u) = sin (x-u) := by
  rw [show toIcoMod (show 0<2*π by positivity) t x-u =
    -(u-toIcoMod (show 0<2*π by positivity) t x) by ring, sin_neg,mod_sin_left]
  rw [show u-x=-(x-u) by ring,sin_neg,neg_neg]

lemma first_window (t x : ℝ) (hs : 0<sin (x-t)) :
    toIcoMod (show 0<2*π by positivity) t x ∈ Ioo t (t+π) := by
  let hp : 0<2*π := by positivity
  have hm := toIcoMod_mem_Ico hp t x
  have h := sin_pos_from_mod (x := toIcoMod hp t x-t) (by linarith [hm.1]) (by linarith [hm.2])
    (by simpa only [mod_sin_sub] using hs)
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

lemma second_window (t x : ℝ) (hs : 0<sin (t-x)) :
    toIcoMod (show 0<2*π by positivity) t x ∈ Ioo (t+π) (t+2*π) := by
  let hp : 0<2*π := by positivity
  have hm := toIcoMod_mem_Ico hp t x
  have hsin : 0<sin (t+2*π-toIcoMod hp t x) := by
    rw [show t+2*π-toIcoMod hp t x=(t-toIcoMod hp t x)+2*π by ring,sin_add_two_pi,mod_sin_left]
    exact hs
  have hpos : t<toIcoMod hp t x := by
    by_contra! hd
    have he : toIcoMod hp t x=t := le_antisymm hd hm.1
    rw [he,show t+2*π-t=2*π by ring,sin_two_pi] at hsin
    exact lt_irrefl _ hsin
  have h := sin_pos_from_mod (x := t+2*π-toIcoMod hp t x) (by linarith [hm.2])
    (by linarith) hsin
  exact ⟨by linarith [h.2],hm.2⟩

lemma third_window (t a b c : ℝ) (ha : a∈Ioo t (t+π)) (hb : b∈Ioo (t+π) (t+2*π))
    (hab : b-a<π) (hca : 0<sin (a-c)) (hbc : 0<sin (c-b)) :
    toIcoMod (show 0<2*π by positivity) (t-π) c ∈ Ioo (a-π) (b-π) := by
  let hp : 0<2*π := by positivity
  let u := toIcoMod hp (t-π) c
  have hm : u∈Ico (t-π) (t-π+2*π) := toIcoMod_mem_Ico hp (t-π) c
  have hAc : 0<sin (a-u) := by dsimp [u]; rwa [mod_sin_left]
  have hBc : 0<sin (u+2*π-b) := by
    rw [show u+2*π-b=(u-b)+2*π by ring,sin_add_two_pi]
    dsimp [u]; rwa [mod_sin]
  have hA0 : 0<a-u := by
    by_contra! h
    by_cases he : a=u
    · have hh : sin (a-u)=0 := by rw [he,sub_self,sin_zero]
      linarith
    have hneg : sin (a-u)<0 :=
      sin_neg_of_neg_of_neg_pi_lt (by grind) (by linarith [ha.1,hm.2])
    linarith
  have hB0 : 0<u+2*π-b := by
    by_contra! h
    by_cases he : u+2*π=b
    · rw [he,sub_self,sin_zero] at hBc
      exact lt_irrefl _ hBc
    have hneg : sin (u+2*π-b)<0 :=
      sin_neg_of_neg_of_neg_pi_lt (by grind) (by linarith [hb.2,hm.1])
    linarith
  have hA := sin_pos_from_mod hA0.le (by linarith [ha.2,hm.1]) hAc
  have hB := sin_pos_from_mod hB0.le (by linarith [hb.1,hm.2]) hBc
  exact ⟨by linarith [hA.2],by linarith [hB.2]⟩

#print axioms third_window
end
end OSP.Pach
