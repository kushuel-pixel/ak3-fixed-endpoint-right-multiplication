# Run in GAP with Read("research/normal-return/check_cubic_shift_frontier.g").
# AK3CubicFrontierResult.factors is the ordered list [shift, signed count].
AK3CubicShiftCheck := function(ok, message)
  if not ok then Error(message); fi;
end;;

AK3CubicShiftSystem := function(low,high)
  local k3, t, f2, f14, f31, check, extension, quadratic, degree14, degree31,
        unpack, action, powers, addAction, rows, target, actions, shared, params, j, k;

  k3 := GF(3);
  t := Indeterminate(k3);
  f2 := t^2+t-One(k3);
  f14 := t^14-t^13-t^11-t^8+t^7-t^6+t^5-t^2+One(k3);
  f31 := t^31-t^30-t^29+t^28-t^27-t^23+t^19-t^18+t^16-t^13+t^12+t^10+t^9+t^8-t^6-t^5-t^4+t^3+t+One(k3);
  check := AK3CubicShiftCheck;
  extension := function(f)
    local field;
    check(IsIrreducibleRingElement(f), "reducible defining polynomial");
    field := AlgebraicExtension(k3, f);
    return rec(field := field, root := RootOfDefiningPolynomial(field), basis := Basis(field), poly := f);
  end;
  quadratic := extension(f2); degree14 := extension(f14); degree31 := extension(f31);
  unpack := function(n, field)
    return Sum([0..Length(field.basis)-1], i -> (QuoInt(n,3^i) mod 3)*field.root^i);
  end;

  # Adjust the upper right entry of y and check the relations as matrix equalities.
  action := function(t1, t2)
    local one, zero, upper, x, run, w0, w1, slope, c, w;
    one := One(t2); zero := Zero(t2);
    upper := function(a,b,c,d,e) return [[a,b,c],[zero,d,e],[zero,zero,one]]; end;
    x := upper(t1*t2,zero,zero,t2,zero);
    run := function(c)
      local y, r, e, a, f, z, d;
      y := upper(one,one,c,one,one)*x^6;
      r := x^2*y^-5*x^-1*y^5; e := x^2*y^-1*x^-1*y;
      a := x*r*x^-1*r^-1; f := x^-1*y^3*x*y^-4;
      z := x^-5*y^-4*x^29; d := z*r*z^-1*e^-1;
      return rec(m := f*r^6*y*a^2*y^-1*a, a := a, d := d, z := z, r := r, e := e,
                 alpha := e[1][1], beta := y[1][1], delta := d[1][3], c := c);
    end;
    w0 := run(zero); w1 := run(one);
    slope := w1.m[1][3]-w0.m[1][3];
    check(not IsZero(slope), "cannot solve for y's upper right entry");
    c := -w0.m[1][3]/slope; w := run(c);
    check(IsOne(w.m) and IsOne(w.a^3), "relations of Q");
    check(w.d=upper(one,zero,w.delta,one,zero) and not IsZero(w.delta), "nonzero discrepancy translation");
    check(w.alpha=t1*t2 and w.beta=(t1*t2)^6, "conjugation scalars");
    return w;
  end;

  # Each row represents one shift k, with entries (alpha-1)*beta^k.
  # Multiplying this matrix on the left by the signed counts gives the target.
  rows := List([low..high], k -> []); target := []; actions := [];
  powers := function(field, a)
    local v, step, out, k;
    v := a^(6*low); step := a^6; out := [];
    for k in [low..high] do
      Add(out, [Coefficients(field.basis,v), Coefficients(field.basis,a*v)]);
      v := v*step;
    od;
    return out;
  end;
  addAction := function(first, a, second, b, knownC)
    local f, big, w, cols, colb, j, i, part, other, one, coeffs, coords, vector, actual;
    if second=fail then
      w := action(a,b);
      if knownC<>fail then check(w.c=unpack(knownC,first), "shared parameter"); fi;
      cols := powers(first,a*b);
      for j in [1..Length(rows)] do Append(rows[j],cols[j][2]-cols[j][1]); od;
      one := Coefficients(first.basis,One(first.field));
    else
      # Coprime degrees preserve irreducibility over the first extension.
      check(Gcd(Length(first.basis),Length(second.basis))=1, "coprime field degrees");
      coeffs := CoefficientsOfUnivariatePolynomial(second.poly);
      f := Sum([0..Degree(second.poly)], i ->
        (IntFFE(coeffs[i+1])*One(first.field))*Indeterminate(first.field)^i);
      big := AlgebraicExtension(first.field,f);
      w := action(a*One(big),RootOfDefiningPolynomial(big));
      cols := powers(first,a); colb := powers(second,b);
      # In the tensor basis, (ab-1)(ab)^(6k) is a difference of two pure tensors.
      coords := z -> Concatenation(List(Coefficients(Basis(big),z), v -> Coefficients(first.basis,v)));
      actual := (w.alpha-One(w.alpha))*w.beta^low;
      for j in [1..Length(rows)] do
        part := cols[j]; other := colb[j]; vector := [];
        for i in [1..Length(other[1])] do
          Append(vector,other[2][i]*part[2]-other[1][i]*part[1]);
        od;
        check(vector=coords(actual), "tensor column in the actual field");
        Append(rows[j],vector);
        actual := actual*w.beta;
      od;
      one := coords(One(big));
    fi;
    Add(actions,w); Append(target,one);
  end;
  shared := [[1158831,3,1627585],[1158831,27,1585217],[3,27,210797],[3,19683,1091285],
    [3,746594,1020499],[3,1321243,1149361],[3,1665669,2381525],[3,2506630,2665124],[3,4244288,1552176]];
  for params in shared do
    addAction(degree14,unpack(params[1],degree14),fail,unpack(params[2],degree14),params[3]);
  od;
  addAction(degree31,degree31.root,fail,degree31.root^3,325116466098775);
  for j in [2..15] do addAction(degree31,degree31.root,fail,degree31.root^(3^j),fail); od;
  addAction(degree31,degree31.root,quadratic,quadratic.root,fail);
  addAction(degree31,degree31.root,degree14,degree14.root,fail);
  check(Length(actions)=26 and Length(target)=9*14+15*31+62+434, "action count and dimension");

  return rec(rows := rows, target := target, actions := actions);
end;;

# With columns for [-R,R-1], certify the obstruction on [-R+1,R-1]
# and produce the unique boundary solution modulo three with its signed lift.
AK3CubicCenteredWindow := function(rows,target,low)
  local k3, check, row, inside, augmented, unit, separator, rank, solution, counts,
        residue, positions, factors, j, radius;
  k3 := GF(3); check := AK3CubicShiftCheck;
  check(Length(rows)=-2*low, "centered window including the left boundary");
  for row in rows do ConvertToVectorRep(row,3); od;
  ConvertToVectorRep(target,3);
  inside := rows{[2..Length(rows)]};
  augmented := Concatenation(inside,[target]);
  unit := List([1..Length(augmented)],i -> Zero(k3)); unit[Length(unit)] := One(k3);
  ConvertToVectorRep(unit,3);
  separator := SolutionMat(TransposedMat(augmented),unit);
  check(separator<>fail and ForAll(inside,row -> IsZero(row*separator)) and target*separator=One(k3),
        "separator for every shift in the interior");

  rank := RankMat(rows);
  check(rank=Length(rows), "rank of boundary rows");
  solution := SolutionMat(rows,target);
  check(solution<>fail and solution*rows=target, "boundary coefficients");
  counts := List(solution, a -> [0,1,-1][IntFFE(a)+1]);
  for residue in [0..3] do
    positions := Filtered([1..Length(counts)],j -> (low+j-1) mod 4=residue);
    if Sum(counts{positions}) mod 2 <> [1,1,1,0][residue+1] then
      counts[residue-low+1] := counts[residue-low+1]+3;
    fi;
    check(Sum(counts{positions}) mod 2=[1,1,1,0][residue+1],"180-point parity");
  od;
  factors := [];
  for j in [1..Length(counts)] do
    if counts[j]<>0 then Add(factors,[low+j-1,counts[j]]); fi;
  od;
  radius := Maximum(List(factors,p -> AbsInt(p[1])));
  check(radius=-low, "boundary word has the claimed radius");
  return rec(factors := factors, signed := counts, separator := separator, rank := rank, radius := radius);
end;;

AK3CubicCheckReadings := function(actions,counts,low)
  local w, value, j, translation, check;
  check := AK3CubicShiftCheck;
  for w in actions do
    value := Zero(w.beta);
    for j in Reversed([1..Length(counts)]) do value := w.beta*value+counts[j]*One(w.beta); od;
    value := w.beta^low*value;
    check((w.alpha-One(w.alpha))*value=One(value),"Laurent evaluation in the actual field");
    translation := One(w.r); translation := List(translation,ShallowCopy);
    translation[1][3] := w.delta*value;
    check(translation*w.z*w.r=w.e*translation*w.z, "endpoint matrix equality");
  od;
end;;

AK3CubicShiftFrontier := function(sourceFile)
  local sys, result, path, chars;
  sys := AK3CubicShiftSystem(-540,539);
  result := AK3CubicCenteredWindow(sys.rows,sys.target,-540);
  path := Concatenation(sourceFile{[1..Last(Concatenation([0],Positions(sourceFile,'/')))]},
                        "cubic_shift_radius540.txt");
  chars := Filtered(StringFile(path), ch -> not ch in " \t\r\n");
  AK3CubicShiftCheck(chars=List(result.signed,n -> "-01234"[n+2]), "stored signed counts for the Lean word");
  AK3CubicCheckReadings(sys.actions,result.signed,-540);
  result.actions := Length(sys.actions);
  return result;
end;;

AK3CubicFrontierResult := AK3CubicShiftFrontier(INPUT_FILENAME());;
Print("actions ",AK3CubicFrontierResult.actions,", rank ",AK3CubicFrontierResult.rank,
  ", minimum radius ",AK3CubicFrontierResult.radius,", nonzero factors ",
  Length(AK3CubicFrontierResult.factors),"\n");
