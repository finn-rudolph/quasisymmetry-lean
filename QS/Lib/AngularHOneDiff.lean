module

public import QS.Lib.AngularHOneJet
import Mathlib.Tactic.Ring

/-! Polynomial Lie derivatives and their interpretation in a normal quotient. -/

@[expose] public section

namespace QS.AngularHOne

/-- Coordinates for a polynomial system and rational expressions on them. -/
inductive Form (ι : Type) where
  | c (q : ℚ)
  | v (i : ι)
  | add (a b : Form ι)
  | sc (r : ℚ) (a : Form ι)
  | mul (a b : Form ι)

namespace Form
variable {ι : Type}

def sq (p : Form ι) := mul p p
def cube (p : Form ι) := mul (sq p) p
def sub (p q : Form ι) := add p (sc (-1) q)

def diff (F : ι → Form ι) : Form ι → Form ι
  | .c _ => c 0
  | .v i => F i
  | .add a b => add (diff F a) (diff F b)
  | .sc r a => sc r (diff F a)
  | .mul a b => add (mul a (diff F b)) (mul b (diff F a))

def init (w : ι → Jet) : Form ι → Jet
  | .c r => Jet.c r
  | .v i => w i
  | .add a b => Jet.add (init w a) (init w b)
  | .sc r a => Jet.sc r (init w a)
  | .mul a b => Jet.mul (init w a) (init w b)

noncomputable section

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

def val (w : ι → A) : Form ι → A
  | .c r => Jet.scalar r
  | .v i => w i
  | .add a b => val w a + val w b
  | .sc r a => Jet.scalar r*val w a
  | .mul a b => val w a * val w b

theorem scalar_map (π : A →ₐ[ℂ] B) (r : ℚ) : π (Jet.scalar r) = Jet.scalar r :=
  π.commutes _

theorem val_init (π : A →ₐ[ℂ] B) (w : ι → A) (q : ι → Jet) (u : Jet.Env B)
    (hw : ∀ i, π (w i) = Jet.val u (q i)) (p : Form ι) :
    π (val w p) = Jet.val u (init q p) := by
  induction p <;> simp only [val,init,map_add,map_mul,scalar_map,Jet.val_c,Jet.val_add,
    Jet.val_sc,Jet.val_mul,hw, *]

theorem val_diff (D : Derivation ℂ A A) (π : A →ₐ[ℂ] B)
    (w : ι → A) (F : ι → Form ι) (h : ∀ i, π (D (w i)) = π (val w (F i))) (p : Form ι) :
    π (D (val w p)) = π (val w (diff F p)) := by
  have hc (r : ℚ) : D (Jet.scalar r) = 0 := D.map_algebraMap _
  induction p <;> simp only [val,diff,D.leibniz,smul_eq_mul,h,hc,map_zero,map_add,
    map_mul,zero_mul,mul_zero,add_zero,zero_add, *]

theorem vanishes (D : Derivation ℂ A A) (π : A →ₐ[ℂ] B)
    (hs : ∀ a, π a = 0 → π (D a) = 0)
    (w : ι → A) (F : ι → Form ι) (h : ∀ i, π (D (w i)) = π (val w (F i)))
    (p : Form ι) (hp : π (val w p) = 0) (n : ℕ) :
    π (val w ((diff F)^[n] p)) = 0 := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    rw [Function.iterate_succ_apply',← val_diff D π w F h]
    exact hs _ ih

end
end Form
end QS.AngularHOne
