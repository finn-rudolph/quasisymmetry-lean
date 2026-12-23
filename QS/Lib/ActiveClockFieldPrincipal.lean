module

public import QS.Lib.ActiveClockFieldScale
public import QS.Lib.ActiveClockFieldPolarInitial
public import QS.Lib.ActiveClockFieldProlong

/-! Leading systems of the two polar equations at a rate pole. -/

@[expose] public section

namespace QS.ActiveClock.Polar

open RowLift Packed Cert MomentField

noncomputable section

variable {K : Type*} [Field K] {x : ℕ → K} {δ : Derivation ℤ K K} {o : K → ℚ} {e : K}

theorem Orbit.DB_val (h : Orbit x δ) : val x DB = x 47 :=
  (h.B_val.diff h.frame_val h.model.consts_ok DB_check.1).trans h.db

theorem Orbit.DDL_val (h : Orbit x δ) : val x DDL = x 48 :=
  ((show Gives x DL (x 46) from fun _ => h.DL_val).diff h.frame_val h.model.consts_ok
    DDL_check.1).trans h.ddl

theorem Orbit.prolonged_eq (h : Orbit x δ) : val x prolonged = 0 := by
  have hm : Gives x M 0 := fun _ => h.M_eq
  have he := ((hm.diff h.frame_val h.model.consts_ok).add
    ((num x 6).mul ((var x 40).mul hm))) prolonged_check.1
  rw [map_zero, mul_zero, mul_zero, add_zero] at he
  exact he

def atPivots (z : ℕ → K) (i : ℕ) : K :=
  if i = 44 then val z (piece L 1) else if i = 45 then val z (piece B 2) else z i

def atQuad (z : ℕ → K) (i : ℕ) : K :=
  if i = 46 then val (atPivots z) (piece DL 2) else atPivots z i

def atFrame (z : ℕ → K) (i : ℕ) : K :=
  if i = 47 then val (atQuad z) (piece DB 3)
  else if i = 48 then val (atQuad z) (piece DDL 3)
  else atQuad z i

theorem atPivots_eq (z : ℕ → K) {i : ℕ} (hi : i ∈ ratesState) : atPivots z i = z i := by
  have he : ∀ j ∈ ratesState, j ≠ 44 ∧ j ≠ 45 := by decide +kernel
  rw [atPivots, ite_eq_right (he i hi).1, ite_eq_right (he i hi).2]

theorem atQuad_eq (z : ℕ → K) {i : ℕ} (hi : i ∈ pivotState) : atQuad z i = atPivots z i := by
  have he : ∀ j ∈ pivotState, j ≠ 46 := by decide +kernel
  rw [atQuad, ite_eq_right (he i hi)]

theorem atFrame_eq (z : ℕ → K) {i : ℕ} (hi : i ∈ quadState) : atFrame z i = atQuad z i := by
  have he : ∀ j ∈ quadState, j ≠ 47 ∧ j ≠ 48 := by decide +kernel
  rw [atFrame, ite_eq_right (he i hi).1, ite_eq_right (he i hi).2]

theorem rates_eq (z : ℕ → K) {i : ℕ} (hi : i ∈ ratesState) : atFrame z i = z i := by
  have hp : i ∈ pivotState := List.mem_append_right _ hi
  rw [atFrame_eq z (List.mem_cons_of_mem _ hp), atQuad_eq z hp, atPivots_eq z hi]

theorem piece_eq {z y : ℕ → K} {p : Packed} {is : List ℕ} (n : ℕ)
    (h : uses p is = true) (he : ∀ i ∈ is, z i = y i) :
    val z (piece p n) = val y (piece p n) := by
  unfold Packed.val Cert.eval
  congr 1
  refine List.map_congr_left fun t ht => ?_
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : digit t.2 i = 0
  · rw [hi, pow_zero, pow_zero]
  rw [he i (suppOk_spec h i (term_support (p := p) (List.mem_filter.mp ht).1 hi))]

theorem pivot_L (z : ℕ → K) : atPivots z 44 = val z (piece L 1) := rfl
theorem pivot_B (z : ℕ → K) : atPivots z 45 = val z (piece B 2) := rfl
theorem quad_DL (z : ℕ → K) : atQuad z 46 = val (atPivots z) (piece DL 2) := rfl
theorem frame_DB (z : ℕ → K) : atFrame z 47 = val (atQuad z) (piece DB 3) := rfl
theorem frame_DDL (z : ℕ → K) : atFrame z 48 = val (atQuad z) (piece DDL 3) := rfl

structure Principal (y : ℕ → K) : Prop where
  L_eq : val y (piece L 1) = y 44
  B_eq : val y (piece B 2) = y 45
  DL_eq : val y (piece DL 2) = y 46
  DB_eq : val y (piece DB 3) = y 47
  DDL_eq : val y (piece DDL 3) = y 48

theorem atFrame_system (z : ℕ → K) : Principal (atFrame z) := by
  constructor
  · rw [atFrame_eq z (by decide : 44 ∈ quadState), atQuad_eq z (by decide : 44 ∈ pivotState),
      pivot_L]
    exact piece_eq 1 flow_support.1 (fun _ h => rates_eq z h)
  · rw [atFrame_eq z (by decide : 45 ∈ quadState), atQuad_eq z (by decide : 45 ∈ pivotState),
      pivot_B]
    exact piece_eq 2 flow_support.2.1 (fun _ h => rates_eq z h)
  · rw [atFrame_eq z (by decide : 46 ∈ quadState), quad_DL]
    apply piece_eq 2 flow_support.2.2.2.2
    intro i hi
    rw [atFrame_eq z (List.mem_cons_of_mem _ hi), atQuad_eq z hi]
  · rw [frame_DB]
    exact piece_eq 3 DB_check.2.2 (fun _ h => atFrame_eq z h)
  · rw [frame_DDL]
    exact piece_eq 3 DDL_check.2.2 (fun _ h => atFrame_eq z h)

def Agrees (o : K → ℚ) (e : K) (x y : ℕ → K) (is : List ℕ) :=
  ∀ i ∈ is, Initial o (x i) (y i) (grade i * -(o e))

namespace Scale

variable (p : Scale x δ o e)
include p

theorem compare {q : Packed} {n : ℕ} {is : List ℕ} {y : ℕ → K} (h₁ : limit q n = true)
    (h₂ : uses q is = true) (h : Agrees o e x y is) :
    Initial o (val x q) (val y (piece q n)) (n * -(o e)) :=
  val_initial_at p.order p.int_ge (neg_neg_of_pos p.pos) h₁ (fun i hi => h i (suppOk_spec h₂ i hi))

theorem pivot_agrees {z : ℕ → K} (h : Agrees o e x z ratesState) :
    Agrees o e x (atPivots z) pivotState := by
  intro i hi
  simp only [pivotState, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with (rfl | rfl) | hi
  · rw [pivot_L, ← p.h.L_val L_ok]; exact p.compare polar_limits.1 flow_support.1 h
  · rw [pivot_B, ← p.h.B_val B_ok]; exact p.compare polar_limits.2 flow_support.2.1 h
  · rw [atPivots_eq z hi]; exact h i hi

theorem quad_agrees {z : ℕ → K} (h : Agrees o e x z ratesState) :
    Agrees o e x (atQuad z) quadState := by
  have h' := p.pivot_agrees h
  intro i hi
  rcases List.mem_cons.mp hi with rfl | hi
  · rw [quad_DL, ← p.h.DL_val]; exact p.compare flow_support.2.2.2.1 flow_support.2.2.2.2 h'
  · rw [atQuad_eq z hi]; exact h' i hi

theorem frame_agrees {z : ℕ → K} (h : Agrees o e x z ratesState) :
    Agrees o e x (atFrame z) allowed := by
  have h' := p.quad_agrees h
  intro i hi
  have hall : ∀ j ∈ allowed, j = 47 ∨ j = 48 ∨ j ∈ quadState := by decide +kernel
  rcases hall i hi with rfl | rfl | hi
  · rw [frame_DB, ← p.h.DB_val]; exact p.compare DB_check.2.1 DB_check.2.2 h'
  · rw [frame_DDL, ← p.h.DDL_val]; exact p.compare DDL_check.2.1 DDL_check.2.2 h'
  · rw [atFrame_eq z hi]; exact h' i hi

theorem V_higher {z : ℕ → K} (h : Agrees o e x z ratesState) :
    Higher o (val (atFrame z) (piece prolonged 4)) (4 * -(o e)) := by
  have hh := p.compare prolonged_check.2.1
    (show uses prolonged allowed = true from (Bool.and_eq_true_iff.mp prolonged_check.2.1).1)
    (p.frame_agrees h)
  simpa using hh.finish p.order p.h.prolonged_eq

end Scale

end

end QS.ActiveClock.Polar
