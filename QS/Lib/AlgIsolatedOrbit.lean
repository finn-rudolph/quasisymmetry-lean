module

public import QS.Lib.AlgIsolatedChart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Enter the T chart from the ordinary polar variables. N is the
frequency divided by squared curvature. The bounded Riccati remainder
W differs between the particular and transverse cases. -/

@[expose] public section

namespace QS.Spin

open MomentField RankTransverse.V

noncomputable section

variable {F : Type} [Field F] [Algebra ℝ F]

structure Orbit (F : Type) [Field F] [Algebra ℝ F] where
  o : F → ℚ
  v : Over o
  D : F → F
  d : IsRealDeriv D
  X : F
  p : F
  T : F
  A : F
  B : F
  N : F
  hT : T ≠ 0
  hN : N ≠ 0
  no : o N = 0
  dN : D N = -2*N*(p-X)
  dp : D p = A*p-B*T
  dT : D T = A*T+B*p

namespace Orbit

variable (j : Orbit F)

def c := j.T⁻¹

def chart : Chart F where
  o := j.o
  v := j.v
  D := fun f => j.c*j.D f
  d := ⟨fun a b => by rw [j.d.add,mul_add],fun a b => by rw [j.d.mul]; ring,
    fun a => by rw [j.d.const,mul_zero]⟩
  x := j.c*j.X
  u := j.c*j.p
  a := j.c*j.A
  b := j.c*j.B
  s := j.c^2*j.D j.B
  z := j.c*j.N

def L := j.c^2*(j.D j.A+2*j.A^2)
def H := j.c^3*(j.D (j.D j.B)+4*j.A*j.D j.B)
def lambda := j.chart.a+j.chart.b*j.chart.u
def radial := j.chart.x*j.chart.u+j.chart.x*j.chart.a+4*j.chart.u*j.chart.a

theorem ct : j.c*j.T = 1 := inv_mul_cancel₀ j.hT

theorem dc : j.D j.c = -j.lambda := by
  rw [c,j.d.inv j.hT,j.dT,lambda]
  change _ = -(j.T⁻¹*j.A+j.T⁻¹*j.B*(j.T⁻¹*j.p))
  have ht := j.hT
  field_simp

theorem slow {x : F} (k : ℝ) (ho : OrdGe j.o x 0)
    (h : j.D x = algebraMap ℝ F k*(j.p-j.X)*x) : Form j.chart 0 x := by
  apply Form.slow ho k
  change j.c*j.D x = algebraMap ℝ F k * (j.c*j.p-j.c*j.X) * x
  rw [h]; ring

theorem invN : Form j.chart 0 j.N⁻¹ := by
  apply j.slow 2 (.of_eq (by rw [j.v.inv j.hN,j.no,neg_zero]))
  rw [j.d.inv j.hN,j.dN,map_ofNat]
  have hn := j.hN
  field_simp

theorem n : Form j.chart 0 j.N := by
  apply j.slow (-2) (.of_eq j.no)
  rw [j.dN,map_neg,map_ofNat]; ring

theorem cis {i : ℕ} (h : Form j.chart i j.chart.z) : Form j.chart i j.c := by
  have e : j.chart.z*j.N⁻¹ = j.c := mul_inv_cancel_right₀ j.hN _
  rw [← e]
  exact h.mul j.invN

theorem invG : (j.p^2+j.T^2)⁻¹ = j.c^2*(1+j.chart.u^2)⁻¹ := by
  change _ = j.c^2*(1+(j.c*j.p)^2)⁻¹
  rw [show 1+(j.c*j.p)^2 = j.c^2*(j.p^2+j.T^2) by
    rw [mul_add,mul_pow,← mul_pow j.c j.T,j.ct,one_pow,add_comm],mul_inv]
  rw [← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ (show j.c ≠ 0 from inv_ne_zero j.hT)),one_mul]

theorem point [CharZero F] (hc : Higher j.o j.c 0) (hx : Higher j.o j.chart.x 0)
    (hu : Higher j.o j.chart.u 0) (ha : Higher j.o j.chart.a 0)
    (hb : Higher j.o j.chart.b 0) (hs : Higher j.o j.chart.s 0) : Point j.chart :=
  ⟨hx,hu,ha,hb,hs,by
    change Higher j.o (j.c*j.N) 0
    simpa using hc.mul j.v (.of_eq j.no),mul_ne_zero (inv_ne_zero j.hT) j.hN⟩

theorem dx {W : F} (h : Form j.chart 0 W) (he : j.D j.X = j.X^2+2*j.N*j.T+W) :
    ∃ t, Form j.chart 0 t ∧ j.chart.D j.chart.x =
    j.chart.x^2-j.lambda*j.chart.x+2*j.chart.z+j.chart.z^2*t := by
  refine ⟨j.N⁻¹^2*W,(j.invN.pow 2).mul h,?_⟩
  change j.c*j.D (j.c*j.X) =
    (j.c*j.X)^2-j.lambda*(j.c*j.X)+2*(j.c*j.N)+(j.c*j.N)^2*(j.N⁻¹^2*W)
  rw [j.d.mul,j.dc,he,
    show (j.c*j.N)^2*(j.N⁻¹^2*W) = j.c^2*W by
      rw [← mul_assoc,← mul_pow,mul_inv_cancel_right₀ j.hN]]
  linear_combination 2*j.c*j.N*j.ct

theorem du : j.chart.D j.chart.u = -j.chart.b*(1+j.chart.u^2) := by
  change j.c*j.D (j.c*j.p) = -(j.c*j.B)*(1+(j.c*j.p)^2)
  rw [j.d.mul,j.dc,j.dp,lambda]
  change j.c*(-(j.c*j.A+j.c*j.B*(j.c*j.p))*j.p+j.c*(j.A*j.p-j.B*j.T)) = _
  linear_combination -j.c*j.B*j.ct

theorem db : j.chart.D j.chart.b = j.chart.s-j.lambda*j.chart.b := by
  change j.c*j.D (j.c*j.B) = j.c^2*j.D j.B-j.lambda*(j.c*j.B)
  rw [j.d.mul,j.dc]; ring

theorem dz : j.chart.D j.chart.z =
    (2*j.chart.x-2*j.chart.u-j.chart.a-j.chart.b*j.chart.u)*j.chart.z := by
  change j.c*j.D (j.c*j.N) =
    (2*(j.c*j.X)-2*(j.c*j.p)-j.chart.a-j.chart.b*j.chart.u)*(j.c*j.N)
  rw [j.d.mul,j.dc,j.dN,lambda]; ring

theorem da : j.chart.D j.chart.a = j.L-2*j.chart.a^2-j.lambda*j.chart.a := by
  change j.c*j.D (j.c*j.A) = j.L-2*(j.c*j.A)^2-j.lambda*(j.c*j.A)
  rw [j.d.mul,j.dc,L]; ring

theorem ds : j.chart.D j.chart.s = j.H-(4*j.chart.a+2*j.lambda)*j.chart.s := by
  change j.c*j.D (j.c^2*j.D j.B) = j.H-(4*(j.c*j.A)+2*j.lambda)*(j.c^2*j.D j.B)
  rw [j.d.mul,j.d.sq,j.dc,H]; ring

end Orbit

structure Weight (w : Chart F) (i : ℕ) : Prop where
  lo : 1 ≤ i
  hi : i ≤ 2
  b : Form w i w.b
  s : Form w i w.s
  z : Form w i w.z

namespace Orbit

variable {j : Orbit F} {i : ℕ}

def Radial (j : Orbit F) (i : ℕ) :=
  ∃ k, Form j.chart i k ∧ 2*j.L = j.radial + 3*j.chart.z + j.chart.z*k

def Angular (j : Orbit F) (i : ℕ) :=
  ∃ k, Form j.chart i k ∧ 2*j.H =
    angular j.chart.x j.chart.u j.chart.a j.chart.b j.chart.s - 10*j.chart.z + j.chart.z*k

def Pressure (j : Orbit F) (i : ℕ) :=
  Form j.chart (i+1) (16*j.chart.b - quad j.chart.x j.chart.u j.chart.a)

theorem rows {W : F} (h : Form j.chart 0 W) (he : j.D j.X = j.X^2+2*j.N*j.T+W)
    (r : ∀ i, Weight j.chart i → Radial j i)
    (a : ∀ i, Weight j.chart i → Angular j i)
    (m : ∀ i, Weight j.chart i → Pressure j i) : Rows j.chart := by
  refine ⟨j.dx h he,j.du,j.db,j.dz,?_,?_,fun i lo hi hb hs hz => m i ⟨lo,hi,hb,hs,hz⟩⟩
  · intro i lo hi hb hs hz
    obtain ⟨k,hk,e⟩ := r i ⟨lo,hi,hb,hs,hz⟩
    refine ⟨k,hk,?_⟩
    rw [j.da,lambda,firstA]
    unfold radial at e
    linear_combination e
  intro i lo hi hb hs hz
  obtain ⟨k,hk,e⟩ := a i ⟨lo,hi,hb,hs,hz⟩
  refine ⟨k,hk,?_⟩
  rw [j.ds,lambda]
  linear_combination e

end Orbit
end
end QS.Spin
