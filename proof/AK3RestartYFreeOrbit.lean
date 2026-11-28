import AK3RestartYFreePeriod

namespace AK3.RestartFreeY
open AK3.Class31Orbit (fQuot fNormal fPi fx fy)
open AK3.RestartBands (baseL U V0 W)
open AK3.RestartCoset
noncomputable section

variable (J : Subgroup fQuot) (c : Cos J)

def YOrbit (q : Cos J) : Prop := ∃ n : ℤ, rightMove J (fy^n) c = q
def Forward (g : fQuot) : Prop := ∀ q, YOrbit J c q → YOrbit J c (rightMove J g q)
def Preserves (g : fQuot) : Prop := Forward J c g ∧ Forward J c g⁻¹

theorem orbit_base : YOrbit J c c := ⟨0,by rw [zpow_zero,rightMove_one]⟩

theorem forward_yPow (n : ℤ) : Forward J c (fy^n) := by
  intro q h
  obtain ⟨m,rfl⟩ := h
  exact ⟨m+n,by rw [zpow_add,rightMove_mul]⟩

theorem preserves_yPow (n : ℤ) : Preserves J c (fy^n) := by
  refine ⟨forward_yPow J c n,?_⟩
  rw [← zpow_neg]
  exact forward_yPow J c (-n)

theorem forward_mul {g h : fQuot} (hg : Forward J c g) (hh : Forward J c h) :
    Forward J c (g*h) := by
  intro q hq
  rw [rightMove_mul]
  exact hh _ (hg _ hq)

theorem preserves_mul {g h : fQuot} (hg : Preserves J c g) (hh : Preserves J c h) :
    Preserves J c (g*h) := by
  exact ⟨forward_mul J c hg.1 hh.1,by
    rw [mul_inv_rev]
    exact forward_mul J c hh.2 hg.2⟩

theorem preserves_inv {g : fQuot} (h : Preserves J c g) : Preserves J c g⁻¹ :=
  ⟨h.2,by rw [inv_inv]; exact h.1⟩

theorem forward_of_fix (d : ℕ) (hd : Period J c (d:ℤ))
    (h3 : Nat.Coprime 3 d) (h4 : Nat.Coprime 4 d) {g : fQuot} (hg : Fix J c g) :
    Forward J c g := by
  intro q h
  obtain ⟨n,rfl⟩ := h
  obtain ⟨a,b,ha,_,e⟩ := smooth_comm g
  obtain ⟨k,hk⟩ := orbit_multiple J c d a hd (smooth_coprime ha h3 h4) n
  have e' : fy^((a:ℤ)*k) * g = g * fy^((b:ℤ)*k) :=
    comm_power_int g a b (by simpa only [zpow_natCast] using e) k
  have hfix : rightMove J g c = c := hg
  exact ⟨(b:ℤ)*k,by rw [hk,← rightMove_mul,e',rightMove_mul,hfix]⟩

theorem preserves_of_fix (d : ℕ) (hd : Period J c (d:ℤ))
    (h3 : Nat.Coprime 3 d) (h4 : Nat.Coprime 4 d) {g : fQuot} (hg : Fix J c g) :
    Preserves J c g :=
  ⟨forward_of_fix J c d hd h3 h4 hg,forward_of_fix J c d hd h3 h4 (fix_inv J c hg)⟩

theorem preserves_all (d : ℕ) (hd : Period J c (d:ℤ))
    (h3 : Nat.Coprime 3 d) (h4 : Nat.Coprime 4 d) (hV : Fix J c Vp) (hW : Fix J c Wp)
    (g : fQuot) : Preserves J c g := by
  have w : Preserves J c Wp := preserves_of_fix J c d hd h3 h4 hW
  have v : Preserves J c Vp := preserves_of_fix J c d hd h3 h4 hV
  have hx : Preserves J c fx := by
    rw [← wp_build_x]
    exact preserves_mul J c (preserves_mul J c (preserves_mul J c
      (preserves_mul J c w (preserves_yPow J c 5)) w) (preserves_yPow J c (-3)))
      (preserves_inv J c v)
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective fNormal g
  change Preserves J c (fPi g)
  refine FreeGroup.induction_on g ?_ ?_ ?_ ?_
  · rw [map_one]
    simpa only [zpow_zero] using preserves_yPow J c 0
  · intro a
    fin_cases a
    · exact hx
    · change Preserves J c fy
      simpa only [zpow_one] using preserves_yPow J c 1
  · intro a ha
    rw [map_inv]
    exact preserves_inv J c ha
  · intro a b ha hb
    rw [map_mul]
    exact preserves_mul J c ha hb

end
open Lean in
run_cmd do
  for n in [``forward_of_fix,``preserves_all] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartFreeY
