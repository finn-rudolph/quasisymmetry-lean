module

public import QS.Lib.IndependentClockExclusionSmoothSymbol
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Normalize the remaining ordinary pole with bounded tilt. -/

@[expose] public section

namespace QS.ClockExclusion

open ActiveClock MomentField LaurentSeries TaylorField Site Parameter

noncomputable section

structure Rapid (u : Site) extends Parameter u where
  κ : ℂ
  k : u.k*z = c κ
  root : κ^2 = -4
  tilt : OrdGe u.o u.x 0
  spin : OrdGe u.o u.Y 0

variable {u : Site}

theorem Site.BoundedLine.rapid (h : u.BoundedLine) : Nonempty (Rapid u) := by
  obtain ⟨y,hy,he⟩ := extract_square h.slope
  have hc : u.o (u.P/u.k) = 0 := by rw [u.ho.div h.speed.ne u.kn,h.speed.order,u.ok]; norm_num
  have hn : y ≠ 0 := by
    intro hz
    rw [hz,map_zero,sub_zero] at he
    exact hc.not_gt (he.resolve_left (div_ne_zero h.speed.ne u.kn))
  let z := c y⁻¹/u.k
  have hz : z ≠ 0 := div_ne_zero (HahnSeries.C_ne_zero (inv_ne_zero hn)) u.kn
  have ho : u.o z = 1 := by
    rw [u.ho.div (HahnSeries.C_ne_zero (inv_ne_zero hn)) u.kn,u.ok,
      u.unit (C_mem _ _) (HahnSeries.C_ne_zero (inv_ne_zero hn))]
    norm_num
  have hd' : derivative ℂ z = -u.P*z := by
    unfold z
    rw [div_eq_mul_inv,derivative_mul,derivative_inv u.kn,u.dk,
      show derivative ℂ (c y⁻¹) = 0 from derivative_C _]
    field_simp [u.kn]
    ring
  have hp : Higher u.o (u.P*z-1) 0 := by
    convert Parameter.raise he (u.bounded (C_mem _ y⁻¹)) using 1
    unfold z
    rw [map_inv₀,sub_mul,mul_inv_cancel₀ (show c y ≠ 0 from HahnSeries.C_ne_zero hn)]
    ring
  let t : Parameter u := ⟨z,hz,ho,div_mem (C_mem _ _) u.state_k,hd',h.speed,hp⟩
  refine ⟨t,y⁻¹,mul_div_cancel₀ _ u.kn,?_,h.tilt,h.spin⟩
  rw [inv_pow,hy]
  norm_num

namespace Rapid

variable (w : Rapid u)

def X := u.x*w.z
def V := u.P*w.z
def U := u.Y*w.z

theorem Xm : w.X ∈ u.E := mul_mem u.xm w.mem
theorem Vm : w.V ∈ u.E := mul_mem (sub_mem u.pm u.xm) w.mem
theorem Um : w.U ∈ u.E := mul_mem u.ym w.mem

theorem x_small : Higher u.o w.X 0 := by
  rw [X,mul_comm]
  exact raise w.zpos w.tilt

theorem u_small : Higher u.o w.U 0 := by
  rw [U,mul_comm]
  exact raise w.zpos w.spin

theorem V_bound : OrdGe u.o w.V 0 :=
  (u.ho.ge_mul w.ordinary.speed.bound w.ge_z).mono (by norm_num)

structure Trial (n : ℕ) (s : ℚ) (a b g : Ser) : Prop where
  lower : -1 < s
  upper : s < 0
  tilt : u.Probe n s w.X ⟨0,a⟩
  speed : u.Probe n s w.V ⟨1,b⟩
  spin : u.Probe n s w.U ⟨0,g⟩

def rate (n : ℕ) (s : ℚ) := s+(n:ℚ)+1

variable {w} {n : ℕ} {s : ℚ} {a b g : Ser}

theorem Trial.p (h : w.Trial n s a b g) :
    u.Probe n s (u.p*w.z) ⟨c 1,a+b⟩ := by
  have hh := h.tilt.add h.speed
  rw [show w.X+w.V = u.p*w.z by unfold X V Site.P; ring] at hh
  rw [map_one]
  refine ⟨hh.smooth,?_,hh.bound,hh.app⟩
  have hb : Higher u.o (u.p*w.z-(0+1)) 0 := hh.base
  rw [zero_add] at hb
  exact hb

theorem Trial.jets (h : w.Trial n s a b g) {f l : Ser} {r : ℂ}
    (hf : u.Probe n s (f*w.z) ⟨c r,l⟩) (hm : f ∈ u.E) (j : ℕ) :
    u.Probe n s (w.toParameter.jet f j) (jetData (rate n s) r b l j) := by
  induction j with
  | zero => simpa only [jet,Function.iterate_zero_apply,Nat.zero_add,pow_one,jetData,initialJet,
      changeJet] using hf
  | succ j ih =>
    have hd := ih.deriv w.toParameter h.speed.smooth h.upper (w.toParameter.jet_mem hm j)
    have hc := Probe.fixed h.upper (u.clock_smooth (C_mem _ (j+1:ℂ)) (n+1))
    rw [Parameter.recur]
    convert hd.add (hc.mul (h.speed.mul ih h.upper) h.upper) using 1
    · rfl
    apply TrivSqZeroExt.ext
    · change c ((j+1:ℂ)*initialJet r j) = 0+c (j+1:ℂ)*(1*c (initialJet r j))
      rw [map_mul,zero_add,one_mul]
    let W := changeJet (rate n s) r b l j
    let A := c (initialJet r j)
    change (((j:Ser)+1-(rate n s:Ser))*W+((j:Ser)+1)*A*b) =
      -(rate n s:Ser)*W+(c (j+1:ℂ)*(1*W+b*A)+0*(1*A))
    rw [map_add,map_one,map_natCast]
    ring

end Rapid
end
end QS.ClockExclusion
