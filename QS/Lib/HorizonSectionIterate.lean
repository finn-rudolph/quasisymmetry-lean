module

public import QS.Lib.HorizonSectionEval

/-! Simultaneous Lie jets from an initial value on the section. The
recursion first evaluates L,B,DL at the current precision, then
uses the velocity formulas to extend every primary series by one. -/

@[expose] public section

namespace QS.IndependentClock.Horizon.Fiber.Jet

open ActiveClock Packed

noncomputable section

def set (Y : Points) (i : ℕ) (g : Series) : Points := fun j => if j = i then g else Y j

def complete (Y : Points) : Points :=
  let Z := set (set Y 44 (row Y rowL)) 45 (row Y rowB)
  set Z 46 (row Z rowT)

def initial (f : ℕ → Packed) : Points := fun i =>
  if i = 44 ∨ i = 45 ∨ i = 46 then fun _ => pad else single (f i)

def next (f : ℕ → Packed) (Y : Points) : Points := fun i =>
  if i ∈ moving then fun
    | 0 => f i
    | n+1 => form Y (Flow.field i) n
  else initial f i

def states (f : ℕ → Packed) : ℕ → Points
  | 0 => complete (initial f)
  | n+1 => complete (next f (states f n))

def jets (f : ℕ → Packed) (n : ℕ) := row (states f n) rowM

variable {R S : Type*} [CommRing R] [CommRing S] {s : ℕ → S} {X : ℕ → R}
  {Δ : Derivation ℤ R R} {π : R →+* S} {n : ℕ} {Y : Points}
  {f : ℕ → Packed}

def Fits (Δ : Derivation ℤ R R) (π : R →+* S) (s : ℕ → S)
    (n : ℕ) (Y : Points) (X : ℕ → R) :=
  ∀ i, Models Δ π s n (Y i) (X i)

theorem Fits.set (hy : Fits Δ π s n Y X) {i : ℕ} {g : Series}
    (hg : Models Δ π s n g (X i)) : Fits Δ π s n (Jet.set Y i g) X := by
  intro j
  unfold Jet.set
  split
  next he => subst j; exact hg
  exact hy j

variable (h : Cut s) (o : System Δ X)
include h o

private theorem complete_val (hy : Fits Δ π s n Y X) : Fits Δ π s n (complete Y) X := by
  have hl := row_val h hy rowL
  have hb := row_val h hy rowB
  rw [o.L] at hl
  rw [o.B] at hb
  have hz := (hy.set hl).set hb
  have ht := row_val h hz rowT
  rw [o.T'] at ht
  exact hz.set ht

variable (hf : ∀ i, primary i → Gives s (f i) (π (X i)))
include hf

private theorem states_val (n : ℕ) : Fits Δ π s n (states f n) X := by
  induction n with
  | zero =>
    apply complete_val h o
    intro i
    unfold initial
    split
    · exact fun _ _ => gives_pad _ _
    next hi =>
      rintro (_|j) hj
      · exact hf i (by simpa only [primary,not_or] using hi)
      omega
  | succ n ih =>
    apply complete_val h o
    intro i
    unfold next
    split
    next hi =>
      rintro (_|j) hj
      · exact hf i (by
          simp only [moving,List.mem_cons,List.not_mem_nil,or_false] at hi
          unfold primary
          omega)
      rw [Function.iterate_succ_apply,o.flow _ hi]
      exact form_val h ih _ _ (by omega)
    next hi =>
      unfold initial
      split
      · exact fun _ _ => gives_pad _ _
      next he =>
        have hp : primary i := by simpa only [primary,not_or] using he
        exact Models.fixed (o.fixed i hp hi) (hf i hp)

theorem jets_val (n i : ℕ) (hi : i ≤ n) : Gives s (jets f n i) 0 := by
  have hm := row_val h (states_val h o hf n) rowM i hi
  rw [o.M,Function.iterate_fixed (map_zero Δ),map_zero] at hm
  exact hm

end
end QS.IndependentClock.Horizon.Fiber.Jet
