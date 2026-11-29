# Run from the repository root with gap -q --quitonbreak and this filename.
# GAP uses ordinary matrix multiplication in the degree-14 field.
Read(ReplacedString(INPUT_FILENAME(),"check_cubic_shift_paths.g","check_cubic_shift_frontier.g"));;

AK3CubicPathAction := function(sourceFile)
  local k3,t,poly,K,basis,one,zero,unpack,encode,x,u,y,a,r,e,f,z,d,m,identity,
        places,unit,vector,embed,matrixOf,ey,ee,id5,dv,hv,gamma,lambdas,ell,
        required,path,signed,read,endpoints,pair,W;
  k3 := GF(3); t := Indeterminate(k3);
  poly := t^14-t^13-t^11-t^8+t^7-t^6+t^5-t^2+One(k3);
  AK3CubicShiftCheck(IsIrreducibleRingElement(poly),"degree-14 field");
  K := AlgebraicExtension(k3,poly); t := RootOfDefiningPolynomial(K);
  basis := Basis(K); one := One(K); zero := Zero(K);
  unpack := n -> Sum([0..13],i -> (QuoInt(n,3^i) mod 3)*t^i);
  encode := v -> Sum([1..14],i -> IntFFE(Coefficients(basis,v)[i])*3^(i-1));
  identity := IdentityMat(6,K);
  x := DiagonalMat(List([13,12,9,12,3,0],i -> t^i));
  u := List(identity,ShallowCopy);
  u[1][2] := one; u[2][3] := one; u[3][6] := one;
  u[1][4] := -one; u[4][5] := one; u[5][6] := one;
  u[1][3] := unpack(210797); u[2][6] := unpack(2380719);
  u[1][5] := unpack(585049); u[4][6] := unpack(4734439);
  u[1][6] := unpack(1415785); y := u*x^6;
  r := x^2*y^-5*x^-1*y^5; e := x^2*y^-1*x^-1*y;
  a := x*r*x^-1*r^-1; f := x^-1*y^3*x*y^-4;
  m := f*r^6*y*a^2*y^-1*a; z := x^-5*y^-4*x^29;
  d := z*r*z^-1*e^-1;
  AK3CubicShiftCheck(IsOne(m) and IsOne(a^3),"relations of Q");

  # V consists of these five entries and V*V=0. Each list is a row of
  # coordinates, so conjugation by y acts by right multiplication by ey.
  places := [[1,3],[2,6],[1,5],[4,6],[1,6]];
  unit := function(ij)
    local b; b := NullMat(6,6,K); b[ij[1]][ij[2]] := one; return b;
  end;
  W := List(places,unit);
  vector := b -> List(places,ij -> b[ij[1]][ij[2]]);
  embed := v -> Sum([1..5],i -> v[i]*W[i]);
  AK3CubicShiftCheck(ForAll(W,b -> ForAll(W,c -> IsZero(b*c))),"square-zero subspace");
  matrixOf := function(g)
    local imgs;
    imgs := List(W,b -> g*b*g^-1);
    AK3CubicShiftCheck(ForAll(imgs,b -> embed(vector(b))=b),"invariant subspace");
    return List(imgs,vector);
  end;
  ey := matrixOf(y); ee := matrixOf(e); id5 := IdentityMat(5,K);
  dv := vector(d-identity);
  AK3CubicShiftCheck(embed(dv)=d-identity,"discrepancy lies in V");
  AK3CubicShiftCheck(RankMat(ee-id5)=5,"unique translation conjugating the endpoints");
  hv := SolutionMat(ee-id5,dv);
  AK3CubicShiftCheck(hv*(ee-id5)=dv,"required translation");
  # Pair an eigenfunctional with the actual discrepancy, rather than discarding
  # the off-diagonal terms of conjugation by y.
  gamma := t^78;
  lambdas := NullspaceMat(TransposedMat(ey-gamma*id5));
  ell := First(lambdas,l -> not IsZero(dv*l));
  AK3CubicShiftCheck(ell<>fail and ey*ell=gamma*ell,"nonzero eigencoordinate of D");
  required := (hv*ell)/(dv*ell);
  path := ReplacedString(sourceFile,"check_cubic_shift_paths.g","cubic_shift_radius540.txt");
  signed := List(Filtered(StringFile(path),c -> not c in " \t\r\n"),c -> Position("-01234",c)-2);
  # Read the ordered word with cancellations between successive powers of y.
  read := function(counts,low)
    local h,n;
    h := y^low;
    for n in counts do h := h*d^n*y; od;
    return h*y^(-low-Length(counts))*z;
  end;
  endpoints := function(counts,low)
    local zz; zz := read(counts,low); return [zz*r,e*zz];
  end;
  pair := endpoints(signed,-540);
  AK3CubicShiftCheck(encode(pair[1][1][6])=2153532 and encode(pair[2][1][6])=2517741,
        "two distinct entries for the ordered 721-factor word");
  return rec(gamma := gamma, required := required, evaluate := function(counts,low)
    local v,i; v := zero;
    for i in Reversed([1..Length(counts)]) do v := v*gamma+counts[i]*one; od;
    return gamma^low*v;
  end, basis := basis, encode := encode, endpoints := endpoints, signed := signed);
end;;

AK3CubicPathResult := AK3CubicPathAction(INPUT_FILENAME());;
AK3CubicShiftCheck(AK3CubicPathResult.encode(AK3CubicPathResult.required)=967541 and
  AK3CubicPathResult.encode(AK3CubicPathResult.evaluate(AK3CubicPathResult.signed,-540))=3344171,
  "the new scalar condition separates the old word");;
Print("721-factor word: entries 2153532 and 2517741; at t^78 need ",
      AK3CubicPathResult.encode(AK3CubicPathResult.required)," and obtained ",
      AK3CubicPathResult.encode(AK3CubicPathResult.evaluate(AK3CubicPathResult.signed,-540)),"\n");

# Append the necessary eigencoordinate to the previous 26 tests. Certify
# the interior by a dual row, then check the boundary word in every matrix.
AK3CubicPathWindow := function(path,sourceFile)
  local low,sys,step,j,result,pair,filename,chars;
  low := -547; sys := AK3CubicShiftSystem(low,546);
  step := path.gamma^low;
  for j in [1..Length(sys.rows)] do
    Append(sys.rows[j],Coefficients(path.basis,step));
    step := step*path.gamma;
  od;
  Append(sys.target,Coefficients(path.basis,path.required));
  result := AK3CubicCenteredWindow(sys.rows,sys.target,low);
  AK3CubicCheckReadings(sys.actions,result.signed,low);
  pair := path.endpoints(result.signed,low);
  AK3CubicShiftCheck(pair[1]=pair[2] and path.evaluate(result.signed,low)=path.required,
                     "new endpoint matrices");
  filename := ReplacedString(sourceFile,"check_cubic_shift_paths.g","cubic_shift_radius547.txt");
  chars := Filtered(StringFile(filename),c -> not c in " \t\r\n");
  AK3CubicShiftCheck(chars=List(result.signed,n -> "-01234"[n+2]),"exact signed counts of the new Lean word");
  return result;
end;;

AK3CubicPathWindowResult := AK3CubicPathWindow(AK3CubicPathResult,INPUT_FILENAME());;
Print("27 actions, rank ",AK3CubicPathWindowResult.rank,", minimum radius ",
      AK3CubicPathWindowResult.radius,", nonzero factors ",
      Length(AK3CubicPathWindowResult.factors),"\n");
