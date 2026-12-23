module

public import QS.Proofs.FlatFrontierActual

/-! Uniform errors of elements of the strip algebra. Only the interior values of representatives
are used for these statements. -/

@[expose] public section

namespace QS.FrontierRows

open Set Filter Topology FlatCollar FrontierStrip FlatFixed FlatRows FrontierOrbit

def Positive (Ω : Zone) := ∀ r n y, Ω r n y → 0 < y.1

theorem positive_slopes (d : FlatCollar) (ε : ℝ) (k : ℤ × ℤ) : Positive (slopes d ε k) := by
  rintro r n y ⟨J,hJ,hx⟩
  exact (hJ.sub hx).2.1

theorem positive_high (N : ℕ) : Positive (highZone N) := fun _ _ _ hy => hy.1

namespace Strip

variable {d : FlatCollar} {ε : ℝ} (s : Strip d ε) {Ω : Zone} {a : ℝ}

def Small (Ω : Zone) (a : ℝ) (f : ℤ → s.C) := Err d Ω a (fun _ n => s.rep (f n))

variable (hp : Positive Ω)

include hp

include s in
theorem within {f g : Family} (hf : Err d Ω a f)
    (he : ∀ r n, n ≠ 0 → ∀ y : Plane, y.1 ∈ Ioo 0 ε → g r n y = f r n y) :
    Err d Ω a g := by
  apply hf.congr
  filter_upwards [Ioo_mem_nhdsGT s.width] with τ ht r n hn y hy hx
  have hh : y.1 ∈ Ioo 0 ε := ⟨hp r n y hy,hx.2.trans_lt ht.2⟩
  filter_upwards [continuousAt_fst.preimage_mem_nhds (isOpen_Ioo.mem_nhds hh)] with z hz
  exact he r n hn z hz

theorem restrict_err {f : Family} {g : ℤ → s.C} (hf : Err d Ω a f)
    (he : ∀ r n, n ≠ 0 → ∀ y : Plane, ∀ hy : y.1 ∈ Icc 0 ε, s.ev y hy (g n) = f r n y) :
    s.Small Ω a g := by
  apply s.within hp hf
  intro r n hn y hy
  exact (s.read _ (Ioo_subset_Icc_self hy)).trans (he r n hn y _)

theorem zero_small : s.Small Ω a (fun _ => 0) :=
  s.restrict_err hp (Err.zero s.valid) (fun _ _ _ _ _ => map_zero _)

namespace Small

variable {s : Strip d ε} {f g : ℤ → s.C} (hf : s.Small Ω a f)

include hf

theorem add (hg : s.Small Ω a g) : s.Small Ω a (fun n => f n + g n) :=
  s.restrict_err hp (Err.add hf hg) fun _ _ _ _ hy => by rw [map_add,s.read _ hy,s.read _ hy]

theorem sub (hg : s.Small Ω a g) : s.Small Ω a (fun n => f n - g n) :=
  s.restrict_err hp (Err.sub hf hg) fun _ _ _ _ hy => by rw [map_sub,s.read _ hy,s.read _ hy]

theorem left (c : s.C) : s.Small Ω a (fun n => c * f n) :=
  s.restrict_err hp (Err.period hf s.width s.valid.length (s.reg c))
    fun _ _ _ _ hy => by rw [map_mul,s.read _ hy,s.read _ hy]

theorem iz : s.Small Ω a (fun n => s.iz n * f n) :=
  s.restrict_err hp (Err.D hf) fun _ _ _ _ hy => by rw [map_mul,s.read _ hy,s.read_iz]

theorem X : s.Small Ω a (fun n => s.X (f n)) :=
  s.restrict_err hp (Err.x hf) fun _ n _ _ hy => by
    have H := s.read_X (s.reg (f n)) hy
    rwa [s.rep_name] at H

theorem P : s.Small Ω a (fun n => s.P n (f n)) :=
  s.restrict_err hp (Err.P s.valid hf) fun _ n _ _ hy => by
    have H := s.read_P hy (s.reg (f n)) n
    rwa [s.rep_name] at H

omit hp in
theorem lower {b : ℝ} (h : b ≤ a) (hb : 1 ≤ b) : s.Small Ω b f :=
  Err.lower s.valid hf h hb

omit hp in
theorem convert {g : ℤ → s.C} (he : ∀ n, f n = g n) : s.Small Ω a g := funext he ▸ hf

end Small
end Strip
end QS.FrontierRows
