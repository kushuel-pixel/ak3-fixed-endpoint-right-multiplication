import RelativeBoundary

namespace AK3.SSeven.FreeCap
open FreeGroup
noncomputable section

abbrev Letter := Fin 2 × Bool
abbrev Word := List Letter
def c : Letter := (0,true)
def t : Letter := (1,true)
def T : Letter := (1,false)
def value (w : Word) : Verify.F := FreeGroup.mk w

theorem value_append (a b : Word) : value (a++b)=value a * value b := rfl

def syl (s : Syll) : Word :=
  if s.1=0 then List.replicate s.2 c
  else [t] ++ List.replicate s.2 c ++ [T]

def word (w : Tape) : Word := w.flatMap syl

theorem c_value : value [c]=Verify.x := rfl
theorem t_value : value [t]=Verify.y := rfl
theorem T_value : value [T]=Verify.y⁻¹ := rfl

theorem coeff_value (n : Nat) : value (List.replicate n c) = Verify.x^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change value ([c] ++ List.replicate n c)=_
    rw [value_append,c_value,ih,pow_succ']
    
theorem power_conj (g a : Verify.F) (n : Nat) : (g*a*g⁻¹)^n=g*a^n*g⁻¹ := by
  induction n with
  | zero => group
  | succ n ih => rw [pow_succ,ih,pow_succ]; group

theorem syl_value (s : Syll) :
    value (syl s) = sylEval Verify.x (Verify.y*Verify.x*Verify.y⁻¹) s := by
  simp only [syl,sylEval]
  split
  · apply coeff_value
  · simp only [value_append,t_value,T_value,coeff_value,power_conj]

theorem word_value (w : Tape) :
    value (word w) = evaluate Verify.x (Verify.y*Verify.x*Verify.y⁻¹) w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change value (syl a ++ word w) = sylEval _ _ a * evaluate _ _ w
    rw [value_append,syl_value,ih]

abbrev Face := Option Sheet
def face : Face → Word
  | none => List.replicate 5 c
  | some i => word (relator i)

structure Cell where
  kind : Face
  sign : Bool
  stem : Word

def boundary (d : Cell) : Word :=
  d.stem ++ (if d.sign then face d.kind else invRev (face d.kind)) ++ invRev d.stem

def tape (ds : List Cell) : Word := ds.flatMap boundary

theorem value_back (w : Word) : value (invRev w) = (value w)⁻¹ := rfl

theorem boundary_value (d : Cell) :
    value (boundary d) =
      value d.stem * (if d.sign then value (face d.kind) else (value (face d.kind))⁻¹) * (value d.stem)⁻¹ := by
  cases h : d.sign <;> simp [boundary,h,value_back,value_append,mul_assoc]

def flip (d : Cell) : Cell := {d with sign := !d.sign}

theorem flip_value (d : Cell) : value (boundary (flip d)) = (value (boundary d))⁻¹ := by
  rw [boundary_value,boundary_value]
  cases h : d.sign <;> simp [flip,h] <;> group

theorem tape_append (a b : List Cell) : tape (a++b) = tape a ++ tape b := by
  simp [tape]

theorem tape_inverse (a : List Cell) : value (tape (a.reverse.map flip)) = (value (tape a))⁻¹ := by
  induction a with
  | nil => change (1:Verify.F)=1⁻¹; simp
  | cons d a ih =>
    rw [List.reverse_cons,List.map_append,tape_append,value_append,ih]
    change (value (tape a))⁻¹ * value (boundary (flip d) ++ []) =
      (value (boundary d ++ tape a))⁻¹
    simp [flip_value,value_append,mul_inv_rev]

def substMap : Verify.F →* Verify.F :=
  FreeGroup.lift (fun i : Fin 2 => if i=0 then Verify.x else Verify.y*Verify.x*Verify.y⁻¹)

theorem subst_x : substMap Verify.x = Verify.x := by
  change substMap (FreeGroup.of 0) = _
  simp [substMap]

theorem subst_y : substMap Verify.y = Verify.y*Verify.x*Verify.y⁻¹ := by
  change substMap (FreeGroup.of 1) = _
  simp [substMap]

theorem basic_image {a : Verify.F} (h : a∈qfRelations) :
    ∃ d : Cell, value (boundary d)=substMap a := by
  rcases h with rfl|rfl|⟨i,rfl⟩
  · refine ⟨⟨none,true,[]⟩,?_⟩
    change value (List.replicate 5 c) = substMap (Verify.x^5)
    rw [coeff_value,map_pow,subst_x]
  · refine ⟨⟨none,true,[t]⟩,?_⟩
    rw [boundary_value,map_pow,subst_y,power_conj]
    change Verify.y * value (List.replicate 5 c) * Verify.y⁻¹ = _
    rw [coeff_value]
  · refine ⟨⟨some i,true,[]⟩,?_⟩
    rw [map_evaluate,subst_x,subst_y]
    change value (word (relator i) ++ []) = _
    rw [List.append_nil,word_value]

theorem conjugate_cell (d : Cell) (u : Word) :
    value (boundary {d with stem := u ++ d.stem}) =
      value u * value (boundary d) * (value u)⁻¹ := by
  rw [boundary_value,boundary_value,value_append]
  group

theorem image_cells {a : Verify.F} (h : a∈qfNorm) :
    ∃ ds : List Cell, value (tape ds)=substMap a := by
  change a ∈ Subgroup.closure (Group.conjugatesOfSet qfRelations) at h
  induction h using Subgroup.closure_induction with
  | mem g hg =>
    rcases Group.mem_conjugatesOfSet_iff.mp hg with ⟨r,hr,conj⟩
    obtain ⟨s,hs⟩ := isConj_iff.mp conj
    obtain ⟨d,hd⟩ := basic_image hr
    obtain ⟨u,hu⟩ : ∃ u : Word, value u = substMap s := Quot.exists_rep _
    refine ⟨[{d with stem := u++d.stem}],?_⟩
    change value (boundary _ ++ []) = _
    rw [List.append_nil,conjugate_cell,hu,hd,← _root_.map_inv,← _root_.map_mul,← _root_.map_mul,hs]
  | one => exact ⟨[],(_root_.map_one substMap).symm⟩
  | mul a b _ _ ia ib =>
    obtain ⟨ds,hd⟩ := ia
    obtain ⟨es,he⟩ := ib
    exact ⟨ds++es,by rw [tape_append,value_append,hd,he,_root_.map_mul]⟩
  | inv a _ ia =>
    obtain ⟨ds,hd⟩ := ia
    exact ⟨ds.reverse.map flip,by rw [tape_inverse,hd,_root_.map_inv]⟩

theorem collapse_cap (h : yQ=1) :
    ∃ ds : List Cell, FreeGroup.Red (tape ds) [c] := by
  have m : Verify.x ∈ qfNorm := (QuotientGroup.eq_one_iff _).mp h
  obtain ⟨ds,e⟩ := image_cells m
  refine ⟨ds,?_⟩
  rw [subst_x,←c_value] at e
  obtain ⟨z,p,q⟩ := FreeGroup.Red.exact.mp e
  have hz := ((FreeGroup.isReduced_iff_not_step).mpr (fun _ => FreeGroup.Red.not_step_singleton)).red_iff_eq.mp q
  simpa [hz] using p

#print axioms collapse_cap
end
end AK3.SSeven.FreeCap
