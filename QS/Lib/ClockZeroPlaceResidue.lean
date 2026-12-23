module

public import QS.Lib.ClockZeroPlaceSigned
public import QS.Lib.ClockZeroPlaceSpeed
import QS.Lib.ParticularPlaceFirstTest
import QS.Lib.ParticularPlaceSecondTest
import QS.Lib.ParticularPlaceBoundary
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# The two nonzero residues

In the open intervals of loss the two indicial roots are exactly
those of the particular problem. At loss four the second root forces
I₂ and B to vanish by reality. At loss six the four full equations
eliminate the oscillator without a new restriction on its profile.
-/

public section

namespace QS.ClockCurve.Curve.ZeroPlace

open LaurentSeries TaylorField ActiveClock UnitPlace Code PressurePlace PressurePlace.Face Cert

variable {u : Curve} {v : Place} {j m : ℂ} {e : ℤ}

theorem Local.loss_cone (w : Local u v) {r : Ser} (hr : r ≠ 0) {d : ℤ} (hd : 0 < d)
    (hl : 0 < v.o r) (hh : v.o r < d*v.o u.k) :
    Inside (w.scales w.nt hr) v (loss d) := by
  rintro ⟨i,j,k⟩ hb hn
  simp [loss,dot] at hb
  change 0 < (i:ℚ)*v.o u.k + (j:ℚ)*v.o w.t + (k:ℚ)*v.o r
  rw [w.ot]
  have hi : 0 ≤ (i:ℚ) := by exact_mod_cast hb.1
  have hj : 0 ≤ (j:ℚ) := by exact_mod_cast hb.2.2
  have hk : 0 ≤ (i:ℚ)+k*d := by exact_mod_cast hb.2.1
  have hd' : 0 < (d:ℚ) := by exact_mod_cast hd
  have h₁ := mul_nonneg hi (sub_nonneg.mpr hh.le)
  have h₂ := mul_nonneg hk hl.le
  have h₃ := mul_nonneg hj (mul_pos hd' w.pos).le
  apply pos_of_mul_pos_right _ hd'.le
  rcases hi.eq_or_lt with h|h
  · rcases hj.eq_or_lt with g|g
    · have h0 : i = 0 := by exact_mod_cast h.symm
      have g0 : j = 0 := by exact_mod_cast g.symm
      have h' : (k:ℚ)*(d:ℚ) ≠ 0 := mul_ne_zero (by
        intro h''
        have k0 : k = 0 := by exact_mod_cast h''
        exact hn (by rw [h0,g0,k0]; rfl)) hd'.ne'
      have ht : 0 < (i:ℚ)+k*d := hk.lt_of_ne (by rw [← h,zero_add]; exact h'.symm)
      nlinarith only [h₁,h₃,mul_pos ht hl]
    nlinarith only [h₁,h₂,mul_pos g (mul_pos hd' w.pos)]
  nlinarith only [h₂,h₃,mul_pos h (sub_pos.mpr hh)]

theorem signed_data (u : Curve) (y : ℕ → ℂ) (e : ℤ) (j m d Z : ℂ) :
    atData e (signProfile u y j) j m d Z =
      vals (signProfile u y j) ((m+1-e*m)*(j*u.n)) ((m+1)*(j*u.n)) (Z*(j*u.n))
        (-2*(e*m*(j*u.n))) (-2*(e*m*(j*u.n))) ((d-2)*(e*m*(j*u.n))) := by
  funext i
  match i with
  | 1 => exact inv_one
  | 0 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17
  | 18 | 19 | 20 | 21 | 22 | 23 | 24 => rfl
  | n + 25 =>
    simp only [atData,putSign,ite_eq_right (by omega : n+25 ≠ 19),vals,
      ite_eq_right (by omega : ¬ n+25 < 2),ite_eq_right (by omega : n+25 ≠ 4),
      ite_eq_right (by omega : ¬ n+25 < 5),ite_eq_right (by omega : ¬ n+25 < 12),
      ite_eq_right (by omega : ¬ n+25 < 19)]
    rfl

namespace Leading

variable (h : Leading u v j m e) (w : Local u v)
include h w

theorem interior_test (ch : Loss) (ho : w.θ ≤ v.o u.K) {D : ℤ}
    (hd : D = 4 ∨ D = 6 ∧ e = -1 ∧ u.B = 0 ∧ u.d.profiles.I₂ = 0)
    (hr : PhaseTest.q u j*u.K ≠ 0) (hh : v.o (PhaseTest.q u j*u.K) < D*v.o u.k) :
    False := by
  let r := PhaseTest.q u j*u.K
  have hl : 0 < v.o r := h.spin.resolve_left hr
  let d := v.o r / v.o u.k
  have h0 : 0 < d := div_pos hl w.hk
  have hD : d < D := (div_lt_iff₀ w.hk).mpr hh
  let Z := (j*u.n)⁻¹
  have hn := mul_ne_zero (sign_ne h.sign) u.nn
  have hz : Z ≠ 0 := inv_ne_zero hn
  obtain ⟨y,f⟩ := signed_frame w.toChart j
  obtain ⟨ht,hs⟩ := h.speed w ho
  let l := w.scales w.nt hr
  have hk : l.atW kt = u.K := by simp [l,Local.scales,kt,Scales.atW,K]
  have ht' : At v (l.atW kt/w.t) (-2*(e*m*(j*u.n))) := hk.symm ▸ hs
  have hb : Rate w.toChart l (2,0,-1) (-2*(e*m*(j*u.n))) ((d-2)*(e*m*(j*u.n))) := by
    have hm : l.order v (2,0,-1) = 2*v.o u.k-v.o r := by
      simp [l,Local.scales,Scales.order,r,sub_eq_add_neg]
    have he : (d:ℂ)*(v.o u.k:ℂ) = (v.o r:ℂ) := by
      exact_mod_cast (show d*v.o u.k = v.o r from div_mul_cancel₀ _ w.hk.ne')
    rw [Rate,hm,← ht,ord_K]
    push_cast
    linear_combination -2*(e*m*(j*u.n))*he
  have hq : At v (PhaseTest.q u j*l.atW (2,0,-1)) (Z*(j*u.n)) := by
    rw [show Z*(j*u.n) = 1 from inv_mul_cancel₀ hn]
    simpa [r,l,Local.scales,Scales.atW,K,mul_assoc] using at_self v hr
  have H : Slots l v interior (PhaseTest.data u j) (atData e (signProfile u y j) j m d Z) := by
    rw [signed_data]
    exact f.slots w.toChart rfl ht' (w.base_rate ht') hb (X := kt)
      (by rw [hk]; exact h.tilt) (by rw [hk]; exact h.rate) hq
  have hi : Inside l v (loss D) :=
    w.loss_cone hr (by rcases hd with h'|⟨h',_⟩ <;> omega) hl hh
  obtain ⟨hQ,_,hC⟩ := PhaseTest.signed_rows u h.sign
  have HH (Y : ℕ → ℂ) (hh' : Slots l v interior (PhaseTest.data u j) Y) :
      eval Y (face interior (8,0,-1) Code.q) = 0 ∧
      eval Y (face interior (10,0,-1) c32) = 0 := by
    rcases hd with rfl|⟨rfl,_,hB,hI⟩
    · exact ⟨hh'.vanish hi ch.q4 hQ,hh'.vanish hi ch.c4 hC⟩
    rw [← ch.qcut,← ch.ccut]
    exact ⟨hh'.vanish hi ch.q6 (cut_row hB hI hQ),hh'.vanish hi ch.c6 (cut_row hB hI hC)⟩
  obtain ⟨hq',hc'⟩ := HH _ H
  rw [ch.qe] at hq'
  rw [ch.ce] at hc'
  have hc : signProfile u y j 2*signProfile u y j 3 = 1 := PhaseTest.profile_n u y
  rcases h.side with rfl|rfl
  · rcases hd with rfl|⟨rfl,he,_⟩
    · exact first_test hc h.sign h.nz h.next hz (by norm_num at hD; exact hD) hq' hc'
    norm_num at he
  have hd6 : d < 6 := by rcases hd with rfl|⟨rfl,_⟩ <;> norm_num at hD <;> linarith
  exact second_test hc h.sign h.nz h.next hz h0 hd6 hq' hc'

end Leading

namespace Leading

variable (h : Leading u v j m e) (w : Local u v)
include h w

theorem fourth (ch : Loss) (ho : w.θ ≤ v.o u.K) : PhaseTest.q u j/u.K ∈ v.reg := by
  by_contra hp
  obtain ⟨hn,hh⟩ := pole hp
  have hq := (div_ne_zero_iff.mp hn).1
  apply h.interior_test w ch ho (D := 4) (Or.inl rfl) (mul_ne_zero hq u.nK)
  rw [v.law.div hq u.nK,ord_K] at hh
  rw [v.law.mul _ _ hq u.nK,ord_K]
  norm_num
  linarith

end Leading

theorem first_ordinary (w : Local u v) (ch : Loss) (ho : w.θ ≤ v.o u.K)
    (h : Leading u v j m 1) : ZeroOrd u v j := by
  have ht : At v (u.x*u.K) (j*u.n) := by
    convert h.tilt using 1
    push_cast
    ring
  have hs := (w.match_shift (h.speed w ho).1 ht).1
  have hq := h.fourth w ch ho
  exact ⟨w.hk,h.sign,w.shift_reg h.sign hs (v.reg.mul_mem w.st.regular hq),
    by rw [mul_comm]; exact h.rate.reg,Or.inl hq⟩

theorem second_cut (w : Local u v) (ch : Loss) (ho : w.θ ≤ v.o u.K)
    (h : Leading u v j m (-1)) : u.B = 0 ∧ u.d.profiles.I₂ = 0 := by
  obtain ⟨z,hz⟩ := w.residue (_root_.div_mem (mem_q u j) (mem_K u)) (h.fourth w ch ho)
  let Z := z/(j*u.n)
  obtain ⟨y,f⟩ := signed_frame w.toChart j
  obtain ⟨ht,hs⟩ := h.speed w ho
  let l := w.scales w.nt w.nt
  have hk : l.atW kt = u.K := by simp [l,Local.scales,kt,Scales.atW,K]
  have ht' : At v (l.atW kt/w.t) (-2*((-1:ℤ)*m*(j*u.n))) := by rw [hk]; exact hs
  have hb : Rate w.toChart l (-2,0,0) (-2*((-1:ℤ)*m*(j*u.n))) ((4-2)*((-1:ℤ)*m*(j*u.n))) := by
    rw [Rate,← ht,ord_K]
    simp [l,Local.scales,Scales.order]
    ring
  have hq : At v (PhaseTest.q u j*l.atW (-2,0,0)) (Z*(j*u.n)) := by
    rw [div_mul_cancel₀ _ (mul_ne_zero (sign_ne h.sign) u.nn)]
    simpa [l,Local.scales,Scales.atW,K,div_eq_mul_inv] using hz
  have H : Slots l v atFour (PhaseTest.data u j) (atData (-1) (signProfile u y j) j m 4 Z) := by
    rw [signed_data]
    exact f.slots w.toChart rfl ht' (w.base_rate ht') hb (X := kt)
      (by rw [hk]; exact h.tilt) (by rw [hk]; exact h.rate) hq
  obtain ⟨hQ,_,hC⟩ := PhaseTest.signed_rows u h.sign
  have eq := H.vanish w.axis_cone ch.qEnd hQ
  have ec := H.vanish w.axis_cone ch.cEnd hC
  rw [ch.qLast] at eq
  rw [ch.cLast] at ec
  have hc : signProfile u y j 2*signProfile u y j 3 = 1 := PhaseTest.profile_n u y
  exact kill_real h.sign (four_test hc h.sign h.nz h.next eq ec)

theorem second_bound (w : Local u v) (ch : Loss) (ho : w.θ ≤ v.o u.K)
    (h : Leading u v j m (-1)) (hB : u.B = 0) (hI : u.d.profiles.I₂ = 0) :
    PhaseTest.q u j/u.k^4 ∈ v.reg := by
  by_contra hp
  obtain ⟨hn,hh⟩ := pole hp
  have hq := (div_ne_zero_iff.mp hn).1
  apply h.interior_test w ch ho (D := 6) (Or.inr ⟨rfl,rfl,hB,hI⟩) (mul_ne_zero hq u.nK)
  rw [v.law.div hq (pow_ne_zero 4 u.nk),v.law.pow u.nk] at hh
  rw [v.law.mul _ _ hq u.nK,ord_K]
  norm_num at hh ⊢
  linarith

theorem second_impossible (w : Local u v) (ch : Loss) (cc : Fast.Checks)
    (cs : Second.verified = true) (ho : w.θ ≤ v.o u.K)
    (h : Leading u v j m (-1)) : False := by
  obtain ⟨hB,hI⟩ := second_cut w ch ho h
  obtain ⟨z,hz⟩ := w.residue (_root_.div_mem (mem_q u j) (pow_mem u.state.1 4))
    (second_bound w ch ho h hB hI)
  let Z := z/(j*u.n)
  obtain ⟨y,f⟩ := signed_frame w.toChart j
  obtain ⟨ht,hs⟩ := h.speed w ho
  let l := w.scales w.nt w.nt
  have hk : l.atW kt = u.K := by simp [l,Local.scales,kt,Scales.atW,K]
  have ht' : At v (l.atW kt/w.t) (2*m*(j*u.n)) := by
    rw [hk]
    convert hs using 1
    push_cast
    ring
  have hb : Rate w.toChart l (-4,0,0) (2*m*(j*u.n)) (-2*(2*m*(j*u.n))) := by
    rw [Rate,← ht,ord_K]
    simp [l,Local.scales,Scales.order]
    ring
  have hq : At v (PhaseTest.q u j*l.atW (-4,0,0)) (j*u.n*Z) := by
    rw [mul_div_cancel₀ _ (mul_ne_zero (sign_ne h.sign) u.nn)]
    simpa [l,Local.scales,Scales.atW,div_eq_mul_inv] using hz
  let Y := signProfile u y j
  have hn : Y 2 = u.n := rfl
  have H : Slots l v atSix (PhaseTest.data u j) (points Y Second.data (params Y j 0 m Z 0 0 0)) := by
    norm_num [points,Second.data,Second.rate,Second.jn,Code.poly,Code.prod,List.foldr,
      Face.zeroF,Code.J,Code.P,Code.Q,Code.n,Code.num,Formula.val,params,hn]
    have hsx : 1+m*2 = m+1-(-1:ℤ)*m := by push_cast; ring
    rw [hsx,add_comm 1 m,← mul_assoc (2:ℂ) m,← neg_mul]
    exact f.slots w.toChart rfl ht' (w.base_rate ht') hb (X := kt)
      (by rw [hk]; exact h.tilt) (by rw [hk]; exact h.rate) hq
  have hz' : ∀ t ∈ Second.rows, eval (PhaseTest.data u j) t.row = 0 := by
    obtain ⟨hq,hc,hm,hn⟩ := all_rows u cc h.sign
    simp only [Second.rows,List.forall_mem_cons,List.not_mem_nil,false_implies,and_true,
      implies_true]
    exact ⟨cut_row hB hI hq,cut_row hB hI hc,cut_row hB hI hm,cut_row hB hI hn⟩
  have hn' : Y 2*Y 3 = 1 := PhaseTest.profile_n u y
  have h19 : Y 19 = j := rfl
  have eq := checks_ok cs hz' w.axis_cone hn' h19 h.sign H
  norm_num [Second.result,Code.prod,List.foldr,Face.power,Code.J,Code.n,Code.P,
    Code.num,Formula.val,params,hn] at eq
  have h0 := h.nz
  have h1 := h.next
  have h2 := sign_ne h.sign
  have h3 := u.nn
  simp [h0,h1,h2,h3] at eq

end QS.ClockCurve.Curve.ZeroPlace
