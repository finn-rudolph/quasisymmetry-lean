module

public import QS.Lib.ParticularAlgJetScale
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The nine coefficients in the angular estimate, using z for
(d−3) k⁴ X²/(4 n p). After multiplication by G² the test is quadratic
in z. It retains the linear coefficient when z is infinitesimal. -/

@[expose] public section

namespace QS.ParticularAlg.Joint

noncomputable section

def R (Y : Germ) := -Y/4
def M (Y d : Germ) := (3/4-d)*Y
def C (Y G d : Germ) := -2*G + (1/4-d)*Y
def L (Y G d j z : Germ) := z + C Y G d * (-j)
def Z (Y G d j z : Germ) := (R Y - L Y G d j z * (-j))/G
def P (Y G d j z : Germ) := (R Y * (-j) + L Y G d j z)/G
def S (Y G d j z : Germ) := R Y * (2+Z Y G d j z)
def B (Y G d j z : Germ) := 4*z + 2*M Y d*(-j) + C Y G d * P Y G d j z
def U (Y G d j z : Germ) :=
  (S Y G d j z*(-j) - R Y*P Y G d j z + B Y G d j z + L Y G d j z * Z Y G d j z)/G
def N (Y G d j z : Germ) :=
  (16+4*Z Y G d j z)*z + M Y d*((4+2*Z Y G d j z)*(-j)+4*P Y G d j z) +
    C Y G d*U Y G d j z

def constant (Y d j : Germ) := -6*d*j*Y^3*(2*d-1)*(4*d-1)
def linear (Y H d : Germ) := -6*(32*H^2 - 32*H*d*Y - 8*H*Y + 12*d^2*Y^2 + Y^2)
def quadratic (Y H d j : Germ) := 12*j*(-8*H+2*d*Y+Y)

def test (Y H d j z : Germ) := constant Y d j + linear Y H d*z + quadratic Y H d j*z^2

def main (k G d j z : Germ) :=
  let Y := k^2
  edge k G j (Z Y G d j z) (P Y G d j z) (U Y G d j z) (R Y) (S Y G d j z) (N Y G d j z)

variable {k Y G H d j z : Germ}

theorem z_eq (h : Sign j) : Z Y G d j z = (-2*G-d*Y+j*z)/G := by
  unfold Z R L C
  congr 1
  linear_combination (-(-2*G+(1/4-d)*Y))*h.sq

theorem p_eq (h : Sign j) : P Y G d j z = -j * Z Y G d j z := by
  rw [P, Z, ← mul_div_assoc]
  congr 1
  linear_combination L Y G d j z*h.sq

theorem u_eq (h : Sign j) (hg : G ≠ 0) :
    G^2 * U Y G d j z =
      (-2*j*(R Y + M Y d) + 4*z)*G + (z-2*j*C Y G d)*(-2*G-d*Y+j*z) := by
  unfold U S B L
  rw [p_eq h, z_eq h]
  field_simp
  ring

theorem polynomial (h : Sign j) (hg : G ≠ 0) (he : G = H-k^2/4) :
    G^2 * main k G d j z = test (k^2) H d j z := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  have hh : H = G+k^2/4 := by rw [he]; ring
  have hu := u_eq (Y := k^2) (z := z) (d := d) h hg
  have hz := (eq_div_iff hg).mp (z_eq (Y := k^2) (z := z) (d := d) h (G := G))
  rw [hh]
  unfold main edge N S test constant linear quadratic
  dsimp only
  rw [p_eq h]
  unfold C R M at *
  generalize Z (k^2) G d j z = w at *
  generalize U (k^2) G d j z = u at *
  linear_combination (12*k^2*(2*d-1))*hu +
    (G*(-144*j*(-k^2/4) + 48*j*(-k^2/4) - 96*z + 144*j*((3/4-d)*k^2)
      -60*k^2*j))*hz + (6*k^2*z*(2*d-1)*(-4*G+4*k^2*d-k^2))*h.sq

end

end QS.ParticularAlg.Joint
