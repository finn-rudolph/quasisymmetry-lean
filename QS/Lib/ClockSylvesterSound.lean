module

public import QS.Lib.ClockSylvester
public import QS.Lib.ClockSylvesterGrid
import Mathlib.Algebra.Field.ZMod

/-! Connect the modular grid checks to the actual profile inputs. The
first grid identifies each bivariate minor, and the second identifies
the two univariate resultants. Polynomial degree bounds are taken from
the projection hypotheses before any specialization. -/

public section
namespace QS.ClockProfile.Kind
open Modular Polynomial

variable {s : Kind} [Fact s.prime.Prime]

private theorem large (s : Kind) : 1250 < s.prime := by cases s <;> decide

private noncomputable def atPoint (s : Kind) (x y : ℕ) : s.Biv →+* ZMod s.prime :=
  (evalRingHom (y : ZMod s.prime)).comp
    ((mapRingHom (evalRingHom (x : ZMod s.prime))).comp (mapRingHom (mapRingHom s.reduce)))

private theorem atPoint_cell (x y : ℕ) (l : Cell s) :
    atPoint s x y (Cell.poly l) = (s.cellValue x y l : ZMod s.prime) := by
  unfold cellValue
  rw [ZMod.natCast_mod]
  induction l with
  | nil => simp [Cell.poly]
  | cons t l ih =>
    rcases t with ⟨i,j,a⟩
    rw [Cell.poly,map_add,ih,List.foldr_cons,Nat.cast_add]
    congr 1
    simp [atPoint]

private theorem atPoint_minor (m : Minor) (x y : ℕ) :
    ((s.residue m).map (evalRingHom (x : ZMod s.prime))).eval (y : ZMod s.prime) =
      (denseMat s.prime 20 (s.numeric s.row m x y)).det := by
  change atPoint s x y (s.mat.submatrix m.row id).det = _
  rw [(atPoint s x y).map_det (s.mat.submatrix m.row id)]
  congr 1
  ext i j : 1
  change atPoint s x y (Cell.poly (P.cell (s.row (m.row i)) j)) = _
  rw [atPoint_cell]
  have get {α : Type} {n : ℕ} (a : Fin n → α) (j : Fin n) (d : α) :
      (List.ofFn a).getD j.val d = a j := by simp [List.getD, j.isLt]
  simp only [denseMat, Matrix.of_apply, numeric, get]

private theorem minorPoint_sound (m : Minor) (A : Table) (x y : ℕ)
    (h : s.minorPoint s.row m A x y = true) :
    ((s.residue m).map (evalRingHom (x : ZMod s.prime))).eval (y : ZMod s.prime) =
      ((biv s.prime A).map (evalRingHom (x : ZMod s.prime))).eval (y : ZMod s.prime) := by
  rw [atPoint_minor, ← specialize_eq, ← value_eq]
  apply confirms_sound h
  intro F V hr
  apply detLoop_sound (Fact.out (p := s.prime.Prime)).pos 20 1 1 _ _ _ _ _ hr
  · simp [numeric]
  · intro row hi
    simp only [numeric,List.mem_ofFn] at hi
    obtain ⟨i,rfl⟩ := hi
    refine ⟨by simp, ?_⟩
    intro v hv
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
    exact Nat.mod_lt _ (Fact.out (p := s.prime.Prime)).pos
  · simp

theorem minorTest_sound (m : Minor) (A : Table)
    (hd : (s.minor m).natDegree ≤ m.height)
    (ht : ∀ i, ((s.minor m).coeff i).natDegree ≤ m.total-i)
    (h : s.minorTest s.row m A = true) :
    A.length = m.height+1 ∧ s.residue m = biv s.prime A := by
  simp only [minorTest,Bool.and_eq_true,Nat.beq_eq,List.all_eq_true,Nat.ble_eq] at h
  obtain ⟨⟨ha,hb⟩,hc⟩ := h
  have he (x : ℕ) (hx : x ≤ m.total) :
      (s.residue m).map (evalRingHom (x : ZMod s.prime)) =
        (biv s.prime A).map (evalRingHom (x : ZMod s.prime)) := by
    refine interpolate (n := m.height) ?_ _ _ ?_ ?_ (fun y hy =>
      minorPoint_sound _ _ _ _ (through (through hc x hx) y hy))
    · exact lt_of_le_of_lt (by cases m <;> decide) (large s)
    · exact natDegree_map_le.trans (natDegree_map_le.trans hd)
    · rw [← specialize_eq]
      apply descending_natDegree_le
      simp [Modular.specialize,ha]
  refine ⟨ha, ?_⟩
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  apply interpolate (n := m.total)
  · exact lt_of_le_of_lt (by cases m <;> decide) (large s)
  · rw [residue, coeff_map]
    exact natDegree_map_le.trans ((ht j).trans (Nat.sub_le _ _))
  · exact biv_coeff _ hb j
  · intro x hx
    have := congrArg (fun p : (ZMod s.prime)[X] => p.coeff j) (he x hx)
    simpa only [coeff_map,coe_evalRingHom] using this

private theorem factorValue_eq (x : ℕ) :
    (s.factorValue x : ZMod s.prime) = (s.factor.map s.reduce).eval (x : ZMod s.prime) := by
  have sub (a : ZMod s.prime) : ((x + s.prime - a.val : ℕ) : ZMod s.prime) =
      (x : ZMod s.prime) - a := by
    rw [Nat.cast_sub (le_trans (ZMod.val_lt a).le (Nat.le_add_left _ _)),
      Nat.cast_add,ZMod.natCast_self,add_zero,ZMod.natCast_zmod_val]
  rw [factorValue,Nat.cast_mul,sub,sub]
  simp [factor]

private theorem resultPoint_sound {m n : ℕ} (A B : Table) (P : List ℕ)
    (ha : A.length = m+1) (hb : B.length = n+1) (x : ℕ)
    (h : s.resultPoint m n A B P x = true) :
    ((biv s.prime A).resultant (biv s.prime B) m n).eval (x : ZMod s.prime) =
      (s.factor.map s.reduce * descending s.prime P).eval (x : ZMod s.prime) := by
  have he := resultant_map_map (biv s.prime A) (biv s.prime B) m n
    (evalRingHom (x : ZMod s.prime))
  rw [← specialize_eq, ← specialize_eq, coe_evalRingHom] at he
  rw [← he, eval_mul, ← factorValue_eq, ← value_eq, ← Nat.cast_mul]
  apply confirms_sound h
  apply eliminate_sound
  · simp [Modular.specialize, ha]
  · simp [Modular.specialize, hb]
  · intro v hv
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hv
    exact value_lt x r
  · intro v hv
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hv
    exact value_lt x r

theorem resultTest_sound {m n N : ℕ} (A B : Table) (P : List ℕ)
    (ha : A.length = m+1) (hb : B.length = n+1) (hn : N ≤ 1248)
    (hd : ((biv s.prime A).resultant (biv s.prime B) m n).natDegree ≤ N+2)
    (hf : s.factor.natDegree = 2)
    (h : s.resultTest m n N A B P = true) :
    (biv s.prime A).resultant (biv s.prime B) m n = s.factor.map s.reduce * descending s.prime P := by
  obtain ⟨len, vals⟩ := Bool.and_eq_true_iff.mp h
  have dp := descending_natDegree_le s.prime P (Nat.ble_eq.mp len)
  apply interpolate (n := N+2) _ _ _ hd
  · apply natDegree_mul_le.trans
    have := natDegree_map_le (p := s.factor) (f := s.reduce)
    omega
  · exact fun x hx => resultPoint_sound A B P ha hb x (through vals x hx)
  · have := large s
    omega

theorem lastTest_sound (P Q : List ℕ) (h : s.lastTest P Q = true) :
    (descending s.prime P).natDegree = 1248 ∧
    IsCoprime (descending s.prime P) (descending s.prime Q) := by
  simp only [lastTest,Bool.and_eq_true,Nat.beq_eq,Bool.not_eq_true',Nat.blt_eq] at h
  obtain ⟨⟨⟨hp, ht⟩, hq⟩, hc⟩ := h
  refine ⟨le_antisymm (descending_natDegree_le _ _ hp.le) ?_, coprime_sound P Q hp hq hc⟩
  cases P with
  | nil => contradiction
  | cons a r =>
    have hl : r.length = 1248 := by simpa using hp
    rw [← hl]
    apply le_natDegree_of_ne_zero
    rw [descending_top]
    intro he
    change Nat.beq (a % s.prime) 0 = false at ht
    rw [← ZMod.val_natCast,he,ZMod.val_zero,Nat.beq_refl] at ht
    contradiction

omit [Fact s.prime.Prime] in
private theorem reduced_degree (m n : Minor) (N : ℕ)
    (ht : ∀ i, ((s.minor m).coeff i).natDegree ≤ m.total-i)
    (hu : ∀ i, ((s.minor n).coeff i).natDegree ≤ n.total-i)
    (bound : m.height*n.total + n.height*m.total ≤ N+2 + m.height*n.height) :
    ((s.residue m).resultant (s.residue n) m.height n.height).natDegree ≤ N+2 := by
  rw [residue, residue, resultant_map_map]
  apply natDegree_map_le.trans
  exact Sylvester.resultant_bound _ _ (by cases m <;> decide) (by cases n <;> decide)
    ht hu bound

/-- Only use the height and total degree data already supplied by
the projection hypotheses. The two grids independently verify the
full polynomials, including all coefficients at exceptional values. -/
theorem tests.sylvester {c : Candidates} (h : s.tests s.row c)
    (hf : s.factor.natDegree = 2)
    (bounds : ∀ m : Minor, (s.minor m).natDegree ≤ m.height ∧
      (∀ i, ((s.minor m).coeff i).natDegree ≤ m.total-i) ∧
      s.factor ∣ (s.minor m).coeff m.height) : s.SylvesterTest := by
  obtain ⟨cf,ch,ck,cp,cq,cl⟩ := h
  obtain ⟨lf,ef⟩ := minorTest_sound .f c.f (bounds .f).1 (bounds .f).2.1 cf
  obtain ⟨lh,eh⟩ := minorTest_sound .h c.h (bounds .h).1 (bounds .h).2.1 ch
  obtain ⟨lk,ek⟩ := minorTest_sound .k c.k (bounds .k).1 (bounds .k).2.1 ck
  have hp := reduced_degree .f .h 1248 (bounds .f).2.1 (bounds .h).2.1 (by decide)
  have hq := reduced_degree .f .k 1186 (bounds .f).2.1 (bounds .k).2.1 (by decide)
  rw [ef,eh] at hp
  rw [ef,ek] at hq
  simp only [Minor.height] at hp hq lf lh lk
  refine ⟨descending s.prime c.P, descending s.prime c.Q, ?_, ?_, lastTest_sound c.P c.Q cl⟩
  · rw [ef,eh]
    exact resultTest_sound (N := 1248) c.f c.h c.P lf lh (by decide) hp hf cp
  · rw [ef,ek]
    exact resultTest_sound (N := 1186) c.f c.k c.Q lf lk (by decide) hq hf cq

omit [Fact s.prime.Prime] in
theorem tests.projection {c : Candidates} {r : Fin 22 → P s}
    (h : s.tests r c) (rows : s.row = r) : s.Projection := by
  rw [← rows] at h
  let : Fact s.prime.Prime := ⟨s.prime_valid⟩
  intro _ φ hφ monic deg bounds D W zero
  exact projection_of_sylvester (h.sylvester deg bounds) φ hφ monic deg bounds D W zero

end QS.ClockProfile.Kind
