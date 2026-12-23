module

public import QS.Proofs.AlgFastBranchPolar
public import QS.Proofs.AlgFastBranchCoordinates
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The signed p chart, including the regular functions used at F.
We only choose the sign after finding a principal pole. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch

noncomputable section

structure Signed (w : Polar) where
  hp : w.p ≠ 0
  j : ℂ
  sq : j^2 = -1

namespace Signed

variable {w : Polar} (u : Signed w)

def J := algebraMap ℂ Germ u.j

theorem sign : u.J^2 = -1 := by rw [J,← map_pow,u.sq,map_neg,map_one]

def t := u.J*w.v
def b := -u.J*w.B
def s := -u.J*w.S

theorem rate : u.b*u.t = w.B*w.v := by
  unfold b t
  linear_combination -w.B*w.v*u.sign

theorem norm : w.r^2*(w.Y*(1-u.t^2)) = 1 := by
  rw [t,mul_pow,u.sign]
  linear_combination w.rq u.hp

theorem dt : w.D u.t = u.b*(u.t^2-1) := by
  rw [t,w.D.leibniz, J, w.D.map_algebraMap,smul_zero,add_zero,smul_eq_mul,w.dv u.hp]
  change u.J * _ = u.b * ((u.J * w.v)^2-1)
  rw [b,mul_pow,u.sign]
  ring

theorem db : w.D u.b = u.s-(w.a-u.b*u.t)*u.b := by
  rw [u.rate,b,w.D.leibniz,J,map_neg,w.D.map_algebraMap,neg_zero,smul_zero,add_zero,
    smul_eq_mul,w.db u.hp]
  unfold s J
  ring

def gens : Set Germ := {w.x,u.t,w.a,u.b,u.s,w.Y,w.c,w.r,w.i}

def ring : Subalgebra ℂ Germ := Algebra.adjoin ℂ u.gens

def X : u.ring := ⟨w.x,Algebra.subset_adjoin (by simp [gens])⟩
def T : u.ring := ⟨u.t,Algebra.subset_adjoin (by simp [gens])⟩
def A : u.ring := ⟨w.a,Algebra.subset_adjoin (by simp [gens])⟩
def B : u.ring := ⟨u.b,Algebra.subset_adjoin (by simp [gens])⟩
def S : u.ring := ⟨u.s,Algebra.subset_adjoin (by simp [gens])⟩
def Y : u.ring := ⟨w.Y,Algebra.subset_adjoin (by simp [gens])⟩
def C : u.ring := ⟨w.c,Algebra.subset_adjoin (by simp [gens])⟩
def R : u.ring := ⟨w.r,Algebra.subset_adjoin (by simp [gens])⟩
def I : u.ring := ⟨w.i,Algebra.subset_adjoin (by simp [gens])⟩

theorem gen : Algebra.adjoin ℂ {u.X,u.T,u.A,u.B,u.S,u.Y,u.C,u.R,u.I} = ⊤ := by
  let M := Algebra.adjoin ℂ ({u.X,u.T,u.A,u.B,u.S,u.Y,u.C,u.R,u.I} : Set u.ring)
  have h : M.map u.ring.val = u.ring := by
    unfold M
    rw [AlgHom.map_adjoin]
    simp only [Set.image_insert_eq, Set.image_singleton]
    rfl
  apply top_unique
  intro x _
  have hx : x.val ∈ M.map u.ring.val := by rw [h]; exact x.property
  obtain ⟨y,hy,he⟩ := hx
  exact (show y = x from Subtype.ext he) ▸ hy

def coords : Coordinates u.ring where
  x := u.X
  t := u.T
  a := u.A
  b := u.B
  s := u.S
  Y := u.Y
  c := u.C
  r := u.R
  i := u.I
  gen := u.gen
  inv := Subtype.ext (inv_mul_cancel₀ (w.shift u.hp))
  norm := Subtype.ext u.norm

theorem induct (g : Germ → Prop)
    (add : ∀ x y, g x → g y → g (x+y)) (mul : ∀ x y, g x → g y → g (x*y))
    (const : ∀ c : ℂ, g (algebraMap ℂ Germ c)) (hx : g w.x) (ht : g u.t)
    (ha : g w.a) (hb : g u.b) (hs : g u.s) (hy : g w.Y)
    (hc : g w.c) (hr : g w.r) (hi : g w.i) : ∀ z ∈ u.ring, g z :=
  fun z hz => u.coords.on_generators (P := fun z => g z.val)
    (fun x y => add x y) (fun x y => mul x y) const hx ht ha hb hs hy hc hr hi ⟨z,hz⟩

end Signed

end

end QS.ParticularAlg.Fast.Branch
