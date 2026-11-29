import AK3LiftCubicSecondTrial

/-! A characteristic-three quotient action on two length-three paths through the degree-14 field. -/
namespace AK3.Lift.CubicPathTable

open scoped commutatorElement
open AK3.Lift.DeepReturn AK3.Lift.MiddleWord AK3.Lift.RowBlocks
open CubicTarget CubicConjugators CubicTrial PackedMatrix
open CubicSecondTrial (MatrixReading)
open SingleCorrection (dx)

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

abbrev T := Table 71 3
private instance : Fact (3 < base) := ⟨by decide⟩
instance : Fact (71*(3*3) < base) := ⟨by decide⟩

private def trit (a i : ℕ) := a / 3^i % 3

/-- Coefficients of t¹⁴ in the original fourteen-dimensional basis. -/
private def reduction : Array ℕ := #[2,0,1,0,0,2,1,2,1,0,0,1,0,1]

private def shift (a : ℕ) : ℕ :=
  (List.range 14).foldr (fun i n =>
    ((if i=0 then 0 else trit a (i-1)) + trit a 13 * reduction[i]!) % 3 + 3*n) 0

/-- An entry is encoded by its fourteen ternary coefficients. Expand the first
coordinates before the last in the power basis and keep the last homogeneous coordinate. -/
def blocksFor (rows : ℕ) (v : Array ℕ) : Table (14*rows+1) 3 :=
  let cols := v.map fun a => ((List.range 14).foldl (fun (s : ℕ × Array ℕ) _ =>
    (shift s.1, s.2.push s.1)) (a,#[])).2
  Table.from (14*rows+1) 3 fun i j =>
    if i < 14*rows then trit (cols[(i/14)*(rows+1)+j/14]!)[j%14]! (i%14)
    else if j=14*rows then 1 else 0

abbrev blocks := blocksFor 5

def storedFor (n : ℕ) (a : Array ℕ) (hn : a.size = n := by decide +kernel)
    (hc : (⟨a,hn⟩ : Grid n) = build n 3 (fun i j => entry 3 a[i]! j) := by decide +kernel) : Table n 3 :=
  ⟨⟨a,hn⟩,_,hc⟩

abbrev stored (a : Array ℕ) (hn : a.size = 71 := by decide +kernel)
    (hc : (⟨a,hn⟩ : Grid 71) = build 71 3 (fun i j => entry 3 a[i]! j) := by decide +kernel) : T :=
  storedFor 71 a hn hc

scoped macro "pathTable(" v:term ")" : term =>
  `(storedFor 71 (eval% (blocks $v).rows.toArray))

/-- Cached values of the two generators, the endpoints and the discrepancy. -/
structure Tables (n : ℕ := 71) where
  (x xi y yi r ri e ei a f z zi d di : Table n 3)

variable {n : ℕ} [Fact (n*(3*3) < base)]

structure Checked (v : Tables n) : Prop where
  xLeft : v.xi*v.x=1
  xRight : v.x*v.xi=1
  yLeft : v.yi*v.y=1
  yRight : v.y*v.yi=1
  readR : v.x^2*v.yi^5*v.xi*v.y^5=v.r
  invR : v.ri*v.r=1
  readE : v.x^2*v.yi*v.xi*v.y=v.e
  invE : v.ei*v.e=1
  readA : v.x*v.r*v.xi*v.ri=v.a
  readF : v.xi*v.y^3*v.x*v.yi^4=v.f
  readZ : v.xi^5*v.yi^4*v.x^29=v.z
  invZ : v.zi*v.z=1
  readD : v.z*v.r*v.zi*v.ei=v.d
  invD : v.di*v.d=1
  cube : v.a^3=1
  middle : v.f*v.r^6*(v.y*v.a^2*v.yi*v.a)=1

variable {v : Tables n} (h : Checked v)
def action : F →* (Table n 3)ˣ := FreeGroup.lift fun i =>
  if i=0 then ⟨v.x,v.xi,h.xRight,h.xLeft⟩ else ⟨v.y,v.yi,h.yRight,h.yLeft⟩

private abbrev Reading := MatrixReading (action h)
local infixl:70 " ⋄ " => MatrixReading.mul
private def rx : Reading h X := ⟨v.x,by unfold action X Verify.x; rw [FreeGroup.lift_apply_of]; rfl⟩
def ry : Reading h Y := ⟨v.y,by unfold action Y Verify.y; rw [FreeGroup.lift_apply_of]; rfl⟩
private def rxi : Reading h X⁻¹ := (rx h).rev v.xi h.xLeft
def ryi : Reading h Y⁻¹ := (ry h).rev v.yi h.yLeft

def rr : Reading h r :=
  (((rx h).pow 2 ⋄ (ryi h).pow 5 ⋄ rxi h ⋄ (ry h).pow 5).cache v.r h.readR).rename (by rw [r_form]; group)
private def rri : Reading h r⁻¹ := (rr h).rev v.ri h.invR
def re : Reading h e :=
  (((rx h).pow 2 ⋄ ryi h ⋄ rxi h ⋄ ry h).cache v.e h.readE).rename e_form.symm
private def rei : Reading h e⁻¹ := (re h).rev v.ei h.invE
private def ra : Reading h dx := (rx h ⋄ rr h ⋄ rxi h ⋄ rri h).cache v.a h.readA
private def rf : Reading h f :=
  ((rxi h ⋄ (ry h).pow 3 ⋄ rx h ⋄ (ryi h).pow 4).cache v.f h.readF).rename (by rw [f_form]; group)
def rz : Reading h trialWord :=
  (((rxi h).pow 5 ⋄ (ryi h).pow 4 ⋄ (rx h).pow 29).cache v.z h.readZ).rename (by unfold trialWord; group)
private def rzi : Reading h trialWord⁻¹ := (rz h).rev v.zi h.invZ
def rd : Reading h discrepancy := (rz h ⋄ rr h ⋄ rzi h ⋄ rei h).cache v.d h.readD
def rdi : Reading h discrepancy⁻¹ := (rd h).rev v.di h.invD

private theorem relations : action h cube=1 ∧ action h middle=1 := by
  constructor <;> apply Units.ext
  · exact ((ra h).pow 3).sound.trans h.cube
  · let b := rf h ⋄ (rr h).pow 6 ⋄ (ry h ⋄ (ra h).pow 2 ⋄ ryi h ⋄ ra h)
    have eq : f*r^6*(Y*dx^2*Y⁻¹*dx)=middle := by
      simp [middle,CubicTarget.v,CubicCover.correction,powerCandidate]
    rw [←eq]
    exact b.sound.trans h.middle

def fromQ : Q →* (Table n 3)ˣ := QuotientGroup.lift _ (action h)
  (Subgroup.normalClosure_le_normal (by
    refine Set.insert_subset (relations h).2 (Set.insert_subset ?_ (Set.singleton_subset_iff.mpr ?_))
    · change action h ⁅cube,X⁆=1
      simp [map_commutatorElement,(relations h).1]
    · change action h ⁅cube,Y⁆=1
      simp [map_commutatorElement,(relations h).1]))

theorem fromQ_project (w : F) : fromQ h (CubicTarget.project w) = action h w := rfl

end AK3.Lift.CubicPathTable
