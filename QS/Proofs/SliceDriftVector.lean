module

public import QS.Proofs.SliceDriftBalance
public import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Elementary differential and moving-frame identities over a commutative
ring. The ring may have nilpotents. In a reduced frame V has length one
and Q = B × V, where B is the transverse derivative of the embedding. -/

@[expose] public section

namespace QS.SliceDrift

open Matrix

abbrev Vec (A : Type*) := Fin 3 → A

variable {A R : Type*} [CommRing A] [CommRing R]

def vd (D : Diff A) (V : Vec A) : Vec A := fun i => D (V i)
def vm (π : A →+* R) (V : Vec A) : Vec R := fun i => π (V i)

section Calculus

variable (D : Diff A) (π : A →+* R) (x : A) (V B : Vec A)

theorem vd_add : vd D (V + B) = vd D V + vd D B :=
  funext fun _ => map_add _ _ _
theorem vd_sub : vd D (V - B) = vd D V - vd D B :=
  funext fun _ => map_sub _ _ _
theorem vd_smul : vd D (x • V) = D x • V + x • vd D V :=
  funext fun _ => dmul _ _ _
theorem vd_dot : D (V ⬝ᵥ B) = vd D V ⬝ᵥ B + V ⬝ᵥ vd D B := by
  simp only [vec3_dotProduct, vd, map_add, dmul]
  ring
theorem vd_cross : vd D (V ⨯₃ B) = vd D V ⨯₃ B + V ⨯₃ vd D B := by
  ext i
  fin_cases i <;> simp [vd, cross_apply, dmul, map_sub, -Derivation.leibniz] <;> ring

theorem vm_add : vm π (V + B) = vm π V + vm π B :=
  funext fun _ => map_add _ _ _
theorem vm_sub : vm π (V - B) = vm π V - vm π B :=
  funext fun _ => map_sub _ _ _
theorem vm_smul : vm π (x • V) = π x • vm π V :=
  funext fun _ => map_mul _ _ _
theorem vm_dot : π (V ⬝ᵥ B) = vm π V ⬝ᵥ vm π B := by
  simp only [vec3_dotProduct, vm, map_add, map_mul]
theorem vm_cross : vm π (V ⨯₃ B) = vm π V ⨯₃ vm π B := by
  ext i
  fin_cases i <;> simp [vm, cross_apply]

theorem vd_commute (E : Diff A) (hc : ∀ a, D (E a) = E (D a)) :
    vd D (vd E V) = vd E (vd D V) := funext fun _ => hc _

theorem cross_of_area (P Q : Vec A) (hv : V ⬝ᵥ Q = 0) (hb : B ⬝ᵥ Q = 0)
    (hp : P ⬝ᵥ Q = 1) (hd : P ⬝ᵥ (B ⨯₃ V) = 1) : Q = B ⨯₃ V := by
  have h : (B ⨯₃ V) ⨯₃ Q = 0 := by
    rw [cross_cross_eq_smul_sub_smul,hb,hv,zero_smul,zero_smul,sub_self]
  have he := cross_cross_eq_smul_sub_smul' P (B ⨯₃ V) Q
  rw [h, map_zero, hp, dotProduct_comm _ P, hd, one_smul, one_smul] at he
  exact (sub_eq_zero.mp he.symm).symm

end Calculus

structure Frame (V Q B : Vec R) (w n : R) : Prop where
  vv : V ⬝ᵥ V = 1
  bv : B ⬝ᵥ V = 0
  bb : B ⬝ᵥ B = w
  wn : w*n = 1
  q : Q = B ⨯₃ V

namespace Frame

variable {V Q B : Vec R} {w n : R} (h : Frame V Q B w n)
include h

theorem vb : V ⬝ᵥ B = 0 := (dotProduct_comm _ _).trans h.bv
theorem vq : V ⬝ᵥ Q = 0 := by rw [h.q,dot_cross_self]
theorem bq : B ⬝ᵥ Q = 0 := by rw [h.q,dot_self_cross]
theorem qq : Q ⬝ᵥ Q = w := by
  rw [h.q,cross_dot_cross,h.bb,h.vv,h.bv]
  ring
theorem split (K L : Vec R) :
    K ⬝ᵥ L = (V ⬝ᵥ K)*(V ⬝ᵥ L) + n*(Q ⬝ᵥ K)*(Q ⬝ᵥ L) + n*(B ⬝ᵥ K)*(B ⬝ᵥ L) := by
  have he := cross_dot_cross Q K Q L
  rw [h.qq, dotProduct_comm K Q] at he
  have hf (Z : Vec R) : Q ⨯₃ Z = (B ⬝ᵥ Z) • V - (V ⬝ᵥ Z) • B := by
    rw [h.q,cross_cross_eq_smul_sub_smul]
  rw [hf,hf] at he
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, h.bv, h.vb, h.vv, h.bb] at he
  linear_combination -n * he + ((V ⬝ᵥ K)*(V ⬝ᵥ L) - (K ⬝ᵥ L)) * h.wn

theorem area_T (P Z : Vec R) (hp : V ⬝ᵥ P = 0) (hq : Q ⬝ᵥ P = 1)
    {s : R} (hs : B ⬝ᵥ P = s*w) :
    P ⬝ᵥ (Z ⨯₃ V) = n*(B ⬝ᵥ Z) - s*(Q ⬝ᵥ Z) := by
  rw [h.split P _,hp,hq,hs,h.q,cross_dot_cross,h.vv,h.bv,
    triple_product_permutation B Z V, ← cross_anticomm B V, dotProduct_neg, ← h.q,
    dotProduct_comm Z Q]
  linear_combination -s * (Q ⬝ᵥ Z) * h.wn

theorem area_D (P Z : Vec R) (hp : V ⬝ᵥ P = 0) (hq : Q ⬝ᵥ P = 1)
    (hz : V ⬝ᵥ Z = -1) : P ⬝ᵥ (B ⨯₃ Z) = -1 := by
  rw [h.split P _,hp,hq,dot_self_cross,h.q,cross_dot_cross,h.bb,h.vb,hz]
  linear_combination -h.wn

end Frame

end QS.SliceDrift
