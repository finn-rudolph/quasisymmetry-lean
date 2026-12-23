module

public import QS.Proofs.CoreFormalFrame

/-! Mixed, unscaled transverse derivatives. The two product formulas retain just
the terms needed at the first possibly nonzero degree. -/

@[expose] public section
noncomputable section
open scoped ContDiff Topology
namespace QS.CoreFormal.Tube

variable (F : Tube)

def rep (L : F.S →+ F.S) : ℕ → F.S →+ F.S
  | 0 => AddMonoidHom.id _
  | k+1 => L.comp (rep L k)

theorem rep_succ (L : F.S →+ F.S) (i : ℕ) (f : F.S) :
    F.rep L (i+1) f = F.rep L i (L f) := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg L ih

def J (i j : ℕ) : F.S →+ F.S :=
  (F.rep F.X i).comp (F.rep F.Y j)

@[simp] theorem J_zero (f : F.S) : F.J 0 0 f = f := rfl

theorem XJ (i j : ℕ) (f : F.S) : F.X (F.J i j f) = F.J (i+1) j f := rfl

theorem JY (i j : ℕ) (f : F.S) : F.J i j (F.Y f) = F.J i (j+1) f := by
  exact congrArg (F.rep F.X i) (F.rep_succ F.Y j f).symm

theorem YJ (i j : ℕ) (f : F.S) : F.Y (F.J i j f) = F.J i (j+1) f := by
  induction i with
  | zero => rfl
  | succ i ih => rw [← F.XJ, ← F.XY, ih, F.XJ]

theorem JX (i j : ℕ) (f : F.S) : F.J i j (F.X f) = F.J (i+1) j f := by
  induction j with
  | zero => exact (F.rep_succ F.X i f).symm
  | succ j ih => rw [← F.YJ, ih, F.YJ]

theorem JD (i j : ℕ) (f : F.S) : F.J i j (F.D f) = F.D (F.J i j f) := by
  induction i with
  | zero =>
    induction j with
    | zero => rfl
    | succ j ih => rw [← F.YJ, ih, F.YD, F.YJ]
  | succ i ih => rw [← F.XJ, ih, F.XD, F.XJ]

/-- Local vanishing near each point of the circle. -/
def LocalZero (f : F.S) : Prop := ∀ x ∈ F.Γ, ∀ᶠ y in nhds x, F.ev y f = 0

/-- All transverse derivatives of degree below m vanish on the circle. -/
def Ord (m : ℕ) (f : F.S) : Prop :=
  ∀ i j : ℕ, i + j < m → ∀ x ∈ F.Γ, F.ev x (F.J i j f) = 0

variable {F} {f g : F.S} {m k : ℕ}

theorem LocalZero.dl (h : F.LocalZero f) {v : E3 → E3} {hv : ContDiff ℝ ∞ v} :
    F.LocalZero (F.dl v hv f) := by
  intro x hx
  filter_upwards [(h x hx).eventually_nhds, F.op.mem_nhds (F.sub hx)] with y hy hyU
  have he : f.val =ᶠ[nhds y] (fun _ => 0) := hy
  rw [F.dl_in hyU, he.fderiv_eq]
  simp

theorem LocalZero.jet (h : F.LocalZero f) (i j : ℕ) : F.LocalZero (F.J i j f) := by
  induction i with
  | zero =>
    induction j with
    | zero => exact h
    | succ j ih => rw [← F.YJ]; exact ih.dl
  | succ i ih => rw [← F.XJ]; exact ih.dl

theorem LocalZero.at_jet (h : F.LocalZero f) (i j : ℕ) {x : E3} (hx : x ∈ F.Γ) :
    F.ev x (F.J i j f) = 0 := (h.jet i j x hx).self_of_nhds

theorem LocalZero.ord (h : F.LocalZero f) (m : ℕ) : F.Ord m f :=
  fun i j _ _ hx => h.at_jet i j hx

theorem ord_zero (f : F.S) : F.Ord 0 f := fun _ _ h => absurd h (Nat.not_lt_zero _)

theorem ord_one (h : ∀ x ∈ F.Γ, F.ev x f = 0) : F.Ord 1 f := by
  intro i j hij
  obtain rfl : i = 0 := by omega
  obtain rfl : j = 0 := by omega
  exact h

theorem Ord.val (h : F.Ord m f) (hm : 0 < m) {x : E3} (hx : x ∈ F.Γ) :
    F.ev x f = 0 := h 0 0 hm x hx

theorem Ord.mono (h : F.Ord m f) (hle : k ≤ m) : F.Ord k f :=
  fun i j hij => h i j (hij.trans_le hle)

theorem Ord.up (h : F.Ord m f)
    (he : ∀ i j, i+j = m → ∀ x ∈ F.Γ, F.ev x (F.J i j f) = 0) : F.Ord (m+1) f := by
  intro i j hij
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hl | hl
  · exact h i j hl
  exact he i j hl

theorem Ord.X (h : F.Ord m f) (hk : k+1 ≤ m) : F.Ord k (F.X f) := by
  intro i j hij x hx
  rw [F.JX]
  exact h _ _ (by omega) x hx

theorem Ord.Y (h : F.Ord m f) (hk : k+1 ≤ m) : F.Ord k (F.Y f) := by
  intro i j hij x hx
  rw [F.JY]
  exact h _ _ (by omega) x hx

theorem Ord.D (h : F.Ord m f) : F.Ord m (F.D f) := by
  intro i j hij x hx
  rw [F.JD]
  exact F.D_zero (h i j hij) hx

theorem Ord.add (h : F.Ord m f) (hg : F.Ord m g) : F.Ord m (f+g) := by
  intro i j hij x hx
  rw [map_add, map_add, h i j hij x hx, hg i j hij x hx, zero_add]

theorem Ord.sub (h : F.Ord m f) (hg : F.Ord m g) : F.Ord m (f-g) := by
  intro i j hij x hx
  rw [map_sub, map_sub, h i j hij x hx, hg i j hij x hx, sub_zero]

theorem Ord.dx (h : F.Ord m f) (hk : k ≤ m-1) : F.Ord k (F.X f) := by
  by_cases hn : k = 0
  · subst k; exact ord_zero _
  exact h.X (by omega)

theorem Ord.dy (h : F.Ord m f) (hk : k ≤ m-1) : F.Ord k (F.Y f) := by
  by_cases hn : k = 0
  · subst k; exact ord_zero _
  exact h.Y (by omega)

theorem Ord.mul (h : F.Ord m f) (hg : F.Ord k g) {n : ℕ} (hn : n ≤ m+k) :
    F.Ord n (f*g) := by
  induction n generalizing f g m k with
  | zero => exact ord_zero _
  | succ n ih =>
    intro i j hij x hx
    cases i with
    | succ i =>
      rw [← F.JX, F.X_mul, map_add, map_add,
        ih (h.dx (k := m-1) (by omega)) hg (by omega) i j (by omega) x hx,
        ih h (hg.dx (k := k-1) (by omega)) (by omega) i j (by omega) x hx, add_zero]
    | zero =>
      cases j with
      | succ j =>
        rw [← F.JY, F.Y_mul, map_add, map_add,
          ih (h.dy (k := m-1) (by omega)) hg (by omega) 0 j (by omega) x hx,
          ih h (hg.dy (k := k-1) (by omega)) (by omega) 0 j (by omega) x hx, add_zero]
      | zero =>
        rw [F.J_zero, map_mul]
        by_cases hm : 0 < m
        · rw [h.val hm hx, zero_mul]
        · rw [hg.val (by omega) hx, mul_zero]

theorem Ord.mul_left (h : F.Ord m f) (g : F.S) : F.Ord m (g * f) :=
  (ord_zero g).mul h (by omega)

theorem Ord.mul_right (h : F.Ord m f) (g : F.S) : F.Ord m (f * g) :=
  h.mul (ord_zero g) (by omega)

/-- At the first possible degree of g, only the value of f matters. -/
theorem Ord.lead (hg : F.Ord k g) (f : F.S) {i j : ℕ} (hij : i+j ≤ k)
    {x : E3} (hx : x ∈ F.Γ) :
    F.ev x (F.J i j (f*g)) = F.ev x f * F.ev x (F.J i j g) := by
  induction i generalizing j g k with
  | zero =>
    induction j generalizing g k with
    | zero => rw [F.J_zero, F.J_zero, map_mul]
    | succ j ih =>
      rw [← F.JY, F.Y_mul, map_add, map_add, hg.mul_left _ 0 j (by omega) x hx,
        zero_add, ih (hg.Y (k := j) (by omega)) (by omega), F.JY]
  | succ i ih =>
    rw [← F.JX, F.X_mul, map_add, map_add, hg.mul_left _ i j (by omega) x hx,
      zero_add, ih (hg.X (k := i+j) (by omega)) (by omega), F.JX]

/-- At the next degree with f zero on the circle, exactly one derivative lands on f. -/
theorem Ord.linear (hg : F.Ord k g) {f : F.S} (hf : F.Ord 1 f)
    {i j : ℕ} (hij : i+j ≤ k+1) {x : E3} (hx : x ∈ F.Γ) :
    F.ev x (F.J i j (f*g)) =
      i * F.ev x (F.X f) * F.ev x (F.J (i-1) j g) +
      j * F.ev x (F.Y f) * F.ev x (F.J i (j-1) g) := by
  induction i generalizing j g k with
  | zero =>
    induction j generalizing g k with
    | zero => simp [hf.val (by decide) hx]
    | succ j ih =>
      rw [← F.JY, F.Y_mul, map_add, map_add, hg.lead _ (by omega) hx,
        ih (hg.dy (k := j-1) (by omega)) (by omega)]
      cases j <;> simp [F.JY]; ring
  | succ i ih =>
    rw [← F.JX, F.X_mul, map_add, map_add, hg.lead _ (by omega) hx,
      ih (hg.dx (k := i+j-1) (by omega)) (by omega)]
    cases i <;> simp [F.JX]; ring

end QS.CoreFormal.Tube
