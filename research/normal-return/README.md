# AK(3) の共通商と整数 Heisenberg 群での同時到達

固定端点は ACC-P000039 の `(fWord,rWord)` と `inputPair`。共通商は
$C=F/\langle\!\langle r,b\rangle\!\rangle$。元の自由群の語に公式の14操作を適用し、
同じ手列の終点を二つの群に写す。

## 次の担当へ

作業ブランチは `research/normal-return-lift`。いま調べている問いは、第二語を $r$ に固定して第一語を $f$ から $u$ に変えたあと、**その同じ $u$ を固定して第二語を $r$ から $e$ に変えられるか**。どちらの段も手数と途中の語長に上限はない。Lean では前者を `Block r f u`、後者を `Block u r e` と書く。[一段の操作の定義](AK3LiftRowBlocks.lean)

現在の対象は $A=[x,r]$, $B=[y,r]$, $u=fr^6 A^i(B^s A^j B^{-s})A^\ell$。Lean の名前空間は `AK3.Lift.OuterPowers` で、引数は `middle s i j l` の順に並ぶ。どの配置でも第一段は `left_block` で通る。$j=1$ の両向き・全配置は `inner_one` で第二段不達。$j$ が偶数で $i+\ell$ が奇数なら、$B^s$ を任意の語 $g$ にしても `even_inner_odd_exterior` が効く。[今回のLean証明](AK3LiftOuterPowers.lean)

**$j=4$ で第二段を渡れる配置はない。** `inner_four` はすべての整数 $s,i,\ell$ で第一段の到達と第二段の不達を示す。さらに `four_dvd_inner` は $4\mid j$ 全体で、$B^s$ を自由群の任意の語 $g$ にしても同じ結論を与える。[Lean 証明](AK3LiftOuterPowers.lean)

| 引き継ぎの具体例 | 検査の法 | 中間語 $u$ の像 | $r,e$ のトレース |
|---|---:|---:|---:|
| 順向き `middle 1 6 4 0` | 409 | $-I$ | 87, 303 |
| 逆向き `middle (-1) 4 4 0` | 47 | $I$ | 29, 25 |

$4\mid j$ のとき、外側の和 $i+\ell$ が奇数なら法251の既存の証明が効く。和が $0\bmod4$ なら法47で $A^4=-I$, $fr^6=I$。和が $2\bmod4$ なら法409で $A^4=-I$, $fr^6=A^2$。どちらも $A^j$ がスカラーなので $gA^jg^{-1}=A^j$ が像で成り立ち、$u$ の像もスカラーになる。両段を渡れたら `central_image_test` により元の行列群で $r,e$ の像は共役になるはずだが、表のトレースが異なる。[中心に写る中間語の検査](AK3LiftMiddleWord.lean)

**$j\equiv4\pmod6$ も両向き・全配置で第二段不達。** 順向きで以前の必要条件に残った $(i,\ell)\equiv(0,0)\pmod6$ には、法3の $3\times3$ 行列を使う。$A^6=I$ かつ $fr^6 B A^4 B^{-1}=I$ なので $u$ は $I$ に写るが、$r,e$ のトレースは $0,1$。これが `forward_four_mod_six` の証明である。逆向きでは9点の置換作用で $A^3=1$ となり、残った $(i,j,\ell)\equiv(1,1,0)\pmod3$ では $u=1$ に写る。$r^2$ は点 $0$ を固定し、$e^2$ は全点を動かす。`backward_one_mod_three` はすべての $j\equiv1\pmod3$ を覆う。[行列と置換の Lean 証明](AK3LiftOuterPowers.lean)

**次の問い。** $j\equiv1\pmod3$ の族で第二段を渡れる語があるなら、向きは順向きで、$j\equiv7\pmod{12}$ かつ $i\equiv\ell\equiv0\pmod3$ が必要になる（`necessary_forward_one_mod_three`）。この合同類に渡れる語があるかは未決。$j=7$ で $(i,\ell)=(0,0)$ そのものは以前の `opposite_pair_at_six` が排除している。[外側が空の場合の定理](AK3LiftOppositePair.lean)

再検査は下の「ソースと再検査」にあるコマンドをリポジトリのルートから実行する。最後の `AK3LiftOuterPowers` が行列・置換の値、剰余類の被覆、公理の監査まで行う。別担当が進めている「同じ補正で三つの係数を同時に0にできるか」の資料は、このREADME末尾にある。

## 結果

* `exists_common_wordRun` は、共通商で終点像が一致する有限の公式手列の存在を証明する。
  公式44手を逆にたどり、組紐関係とべき関係から、$C$ において短い出口語
  $e$ が $f$ の正規閉包に属することを示す。空の第二行に $e$ を作った後、
  既報の `backwardMoves` 62手をつなぐ。前半の手列には存在証明を用いている。
* `extend_common_hit` は、共通商で着く任意の手列を接頭部として保存し、後ろに有限列を
  付けて、共通商と整数 Heisenberg 群の両方で終点像を合わせる。
  `exists_joint_wordRun` はこの存在を前提なしで述べる。
* 自由群で実際に着く条件は、二語それぞれの左誤差（到着語 × 目標語の逆元）が
  ともに単位元になること。`exact_iff_errors_one` は自由簡約語の等号まで含める。
  `common_iff_errors_in_kernel` は共通商で一致する条件を二つの核所属で表す。
  `error_step` は比較する二状態を同じ一手で動かしたときの誤差を14操作ごとに与える。

三つの整数 $(i,j,k)$ の積には
$(i+i', j+j', k+k'+ij')$ を使う。始点の像は
$((0,-1,-3),(1,0,-5))$、目標の像は $((0,-1,-3),(1,0,-4))$。
`m13` 一手でこれらの像は一致する。

共通商での到達後、$y$ 指数と行列式から第二語の $x$ 指数は ±1。
第二語の反転と第一語への右乗法で二つの指数ベクトルを目標値に合わせられる。
次に `[m2,m12,m3,m13]` が第一語の中心座標だけを1増やし、
`m13` が第二語の中心座標だけを1増やす。逆列でそれぞれ1減らせる。
この補正中、共通商の語対は各手で一定。自由群そのものでの固定端点到達は未決。

続報では、任意の有限段での同時到達と、一つのべきで補正する手列全体の排除を検査した。[証明・深さ3の数値例・手列の生成](deep-return-ja.md)

## ソースと再検査

一般補題は `AK3NormalReturn.lean`、公式手列への変換・誤差の更新式は `AK3Lift.lean`、
整数座標での補正は `AK3LiftHeisenberg.lean`、具体語への適用と公理監査は
`AK3LiftEndpoints.lean` にある。Lean 4.35.0 とリポジトリの mathlib を使う。
リポジトリのルートから次のように実行できる。

~~~sh
lake exe cache get
lake env python3 verify.py --build-dir "$PWD/.lake/endpoint-replay" --jobs 4
lake env bash -ec '
  objects="$PWD/.lake/endpoint-replay"
  export LEAN_PATH="$objects:$LEAN_PATH"
  cd research/normal-return
  for m in AK3NormalReturn AK3Lift AK3LiftHeisenberg AK3LiftEndpoints AK3LiftDeepReturn AK3LiftPowerRepair AK3LiftFeedback AK3LiftCrossing AK3LiftPolygon AK3LiftEarlyTurn AK3LiftFirstExcursion AK3LiftRepairFrame AK3LiftAlignedReturn AK3LiftAlignedLength AK3LiftThreeWrites AK3LiftRowBlocks AK3LiftExitRow AK3LiftMiddleWord AK3LiftPower22 AK3LiftPower40 AK3LiftPower48 AK3LiftPower54 AK3LiftPower180 AK3LiftRowWords AK3LiftPower18900 AK3LiftMovingColor AK3LiftMovingAffine AK3LiftRecolor AK3LiftRealRecolor AK3ReviewNormalClosure AK3LiftSameMiddle AK3LiftMiddleCorrections AK3LiftSingleCorrection AK3LiftPlacedCorrection AK3LiftInverseCorrection AK3LiftOppositePair AK3LiftOuterPowers; do
    lean -DwarningAsError=true -o "$objects/$m.olean" "$m.lean"
  done
'
~~~

今回の検査では元のソースのうち `EndpointProjection` と `AK3SSevenReplayAll` が
取り込むモジュールをビルドした。上の手順では既存の検証スクリプトで依存物を用意する。
第二語のズレが3手目で第一語に現れる仕組みと、補正を入れる場所による手数の下限を検査した。[62手の前後の比較](deep-return-ja.md#第二語のズレが第一語へ移るまで)

さらに、第一語を単位元に写す有限群すべてで同時に出口へ着く手列と、そのズレを拾う別の11点作用を検査した。[二つの11点検査の比較](deep-return-ja.md#どの有限検査が補正後のズレを見分けられるか)

第一語が動く11点検査まで同じ手列で通す補正を構成した。整数直線・正多角形・5点の倍率3の作用を同時に合わせた後にも、別の5点作用に周期の差が残る。[新しい経路と追加の右乗法の下限](deep-return-ja.md#第一語が動く11点検査も同じ手列で通る)

7手目で曲がると、以前の全検査を保ちながら短い出口まで第二語の周期2を一手ごとに維持できる。[早い分岐の証明と具体列](deep-return-ja.md#周期5を生む前に分岐する)

8手目で第一語を動かし、9手目で第二語に固定点を作れる。短い出口へ着くには、その第一語が途中で $f$ の正規閉包を出ている間に第二語へ右乗法する必要がある。[8手目の分岐と二通りの戻し方](deep-return-ja.md#第一語を動かす8手目とその第一語を使う9手目)

27手で二つの5点作用の両行と指数和が同時に一致する。第一語には平行移動が残り、短い出口へ戻るすべての続きで、共通固定点を初めて作る共役の前後に第一語への右乗法が必要になる。[具体列と復帰の条件](deep-return-ja.md#27手目の第一語と二語の共通固定点)

28手目の両枝で共通固定点を作り、すべての座標を戻すと、座標2で第一語に色交換が残る。商群の循環簡約長から、どちらの28手目からも第一語の復帰に追加の右乗法が少なくとも3回必要になる。[44手と45手の具体列と長さによる排除](deep-return-ja.md#28手目の二枝で共通固定点を作る)

28手目の両枝について、3回で第一語が戻ると仮定すると、4本の境界語の間に平面的な配置が必要になる。循環簡約語の符号はどの配置とも合わず、復帰の最少回数は4か5に絞られる。[証明・形式化の範囲・配置検査の再実行](deep-return-ja.md#追加の右乗法3回では戻れない)

最後のモジュールは監査対象の宣言名と推移的公理を出力し、
`propext`、`Classical.choice`、`Quot.sound` 以外があれば失敗する。

[固定語と62手](https://github.com/kushuel-pixel/ak3-fixed-endpoint-right-multiplication/blob/f778250bd0d4f8dd33f338599d0e1089e3e55b97/proof/AK3SSevenWords.lean) ·
[公式44手](https://github.com/kushuel-pixel/ak3-scored399-submission/blob/main/AK3_SUBMISSION_2026-11-27_rev2/01_SUBMISSION_ja.md)

任意の経路で、どちらかの行に短い出口語 $e$ が共役・反転を許して現れることと、元の固定端点への到達が同値になる。第二語が $e$ になった時点の第一語は、第二語を固定したまま $f$ に戻せる。[一行だけを目標にできる理由と次の問い](deep-return-ja.md#どちらかの行に出口語が現れるか)

同じ中間語 $u$ を二つの区間で使うと、第二語を合わせる際の符号が一意に決まる。二つの無限族を両側から絞り、有限群の大きさに上限を設けた共役検査の限界も証明した。[中間語の条件と具体的な排除](deep-return-ja.md#同じ中間語を両側から絞る)

前の11作用を通った $u=f r^{22}$ は、14点の作用で右の区間から排除される。同じ証明は $k\equiv1\pmod7$ のすべてに適用できる。[固定点で指数22を排除する証明](deep-return-ja.md#指数22を14点の固定点で排除する)

同じ14点で生成元の作用を変えると、指数40を含む $k\equiv4\pmod{12}$ も排除できる。今回は $r$ が2点を固定し、$e$ が全点を動かす。[指数40の証明と前の作用との比較](deep-return-ja.md#指数40を同じ14点の別の作用で排除する)

指数48では、30点の置換と19を法とする行列の両方が右の区間を排除する。二つの検査が効く指数は異なり、合わせると周期2520に残る剰余は35個になる。[指数48の二つの証明](deep-return-ja.md#指数48を二つの有限群で排除する)

指数54で見つけた二つの行列検査を加えると、右の区間を渡れる指数は180の非零倍数に限られる。有限検査に残る剰余と、その先を見分けられる有限群の条件も検証した。[指数54と180の倍数条件](deep-return-ja.md#指数54を排除すると180の倍数が残る)

指数180で $r^{180}$ と $x$ の非可換性を具体的に確かめた。さらに $k=180t$ の係数を検査すると、$-18900<k<56700$ の全域で右の区間が排除される。[180の倍数をまとめて検査する証明](deep-return-ja.md#指数180とその倍数をまとめて調べる)

前回の両端は17を法とする一つの検査で落ちる。さらに二つの元の行を任意の順に組んだ中間語でも、右に渡れるなら $r$ の正味の個数は183,783,600の非零倍数になる。生成元 $x$ を途中に入れ、実際にこの語の族を出る例も検査した。[並べ替えに残る制約と共役を入れた経路](deep-return-ja.md#二つの行をどの順に組んでも残る制約)

指数を動かすと、全ての整数で中間語を止めつつ二語の固定位置を追える。元の二色を戻すと、全ての $k\ge100$ で固定点の差を残せる一方、中間語も色を動かす。負の最初の候補では二語とも固定点を持つ。[全整数のLean証明と正負の候補の検査](deep-return-ja.md#指数を動かして二色のズレを追う)

色を座標ごとに塗り直すと、$k=1$ の実数直線で中間語を全点で止め、原点に二色の差を残せる。正負の最初の候補 $\pm183783600$ は有限直線の塗り直しで両方とも排除でき、$|k|<367567200$ の全域で右の区間は不達になる。[塗り方・検査の再実行・実数上の構成](deep-return-ja.md#中間語が全点の色を保つ塗り直し)

第一語を途中で動かせる場合も、$u=fr^k$、$|k|<367567200$ として $(u,r)$ から第二語が $e$ に達するには、$u$ の正規閉包の外にある第一語を第二語へ掛ける一手が要る。終点で第一語がその正規閉包に戻る場合、その一手の前後に第一語への右乗法が必要になる。[公式手列での必要条件](AK3ReviewNormalClosure.lean)

三段の経路では、第一段を終えたのと同じ語を第二段で固定する。$fr^k$ と $x^k y^{-1}$ の指数和はいずれも $(k,-1)$ だが、$|k|<367567200$ では前者は第一段だけ、後者は第二段だけを通れる。$k=2$ では、第一段を両方とも通る二語でも9点検査の反応が分かれ、10点検査では両方の第二段を排除できる。[同じ中間語での接続条件と具体例](AK3LiftSameMiddle.lean)

三段経路の中間語は、共役と反転をそろえると $fr^k c$ と書ける。補正 $c$ は $[x,r]$ と $[y,r]$ の正規閉包をちょうど全体として動く。$k\equiv6\pmod 9$ では、$[y,r]$ と $[x,r]^7$ の共役や逆元を任意順に何個掛けても、第二段は不達。$k\equiv6\pmod{90}$ では、補正 $[x,r^{10}]$ が9点で動いても、10点では第二段が落ちる。補正 $[x,r]$ は同じ指数で両方の作用を動かすが、別の9点作用が第二段を排除する。この作用は $6\mid k$、$j\equiv1\pmod 9$ の全域で $fr^k[x,r]^j$ を排除する。[中間語を漏れなく表す定理と置換作用の証明](AK3LiftMiddleCorrections.lean)

$A=[x,r]$, $B=[y,r]$ とする。$k\equiv6\pmod{60}$ なら、すべての整数 $j$ について $fr^k A^j$ を第一段で作れるが、その語を固定した第二段は不達。$j$ を9で割った余り $0,2,3,5,8$ を法19の行列、$1,4,7$ を法53の行列、$6$ を10点置換で排除した。$A^9$ と $B^{270}$ の正規閉包に入る語を $A^j$ の後ろに掛けても同じ結論が成り立つ。[全整数を覆うLean証明](AK3LiftSingleCorrection.lean)

$k=6$ で $A$ の直後に $B$ を一つ入れると、七つの作用すべてで $fr^6AB$ の像は $x$ の像と可換でなくなる。別の7点作用では同じ中間語が全点を固定し、$r^7=1$ と $e^7\ne1$ が第二段を排除する。この排除は $k\equiv6\pmod 7$, $j\equiv1\pmod 5$, $h\equiv1\pmod 4$ の $fr^k A^j B^h$ に広がる。[二種類を混ぜた補正のLean証明](AK3LiftSingleCorrection.lean)

$k=6$ では、補正に $B$ を一つ入れる位置を自由に選べる場合も排除できる。すべての整数 $i,\ell$ について、第一段では $u=fr^6 A^i B A^\ell$ を作れる。この同じ $u$ を固定すると、第二段で何手かけても $r$ から $e$ には渡れない。$i,\ell$ を6で割った余りの36組を、12個の行列作用と二つの9点置換作用で覆った。最後の組の代表 $i=3,\ell=5$ では、法193で $u$ の像はスカラー行列 $125I$、$r,e$ のトレースはそれぞれ16と62になる。[全配置を覆うLean証明](AK3LiftPlacedCorrection.lean)

同じ証明は $k\equiv6\pmod{2880}$、$h\equiv1\pmod{41677020}$ の $fr^k A^i B^h A^\ell$ にも通る。さらに $A^6$ と $B^{41677020}$ の正規閉包に属する任意の語を右に掛けてよい。$B^h$ を末尾に置く場合は、三つの検査だけで $k\equiv6\pmod{18}$、$h\equiv1\pmod{42}$ の全域を覆える。[周期を動かす定理と正規閉包の範囲](AK3LiftPlacedCorrection.lean)

$B$ を逆向きに一つ入れた $u=fr^k A^i B^{-1} A^\ell$ は、$6\mid k$ なら、すべての整数 $i,\ell$ で第一段を通り、同じ $u$ を固定する第二段は不達になる。新しい11点作用では $A$ の像は恒等置換、$f$ と $B$ の像は同じ位数4の置換である。$6\mid k$ なら $r^k$ も恒等置換になるので、$B^{-1}$ が $f$ をちょうど打ち消す。一方、$r^6$ は恒等置換で $e^6$ は点を動かす。前回と合わせ、$k=6$ の補正語を $A^{\pm1},B^{\pm1}$ で書いて第二段を渡るには、$B$ または $B^{-1}$ の文字が合計で少なくとも二つ必要になる。[逆向きの証明と正負を合わせた定理](AK3LiftInverseCorrection.lean)

任意の符号付き補正語 $w(A,B)$ について、$s_A,s_B$ をそれぞれの正味の個数とする。11点作用で $fr^k w(A,B)$ が全点を固定する条件は、ちょうど $k\equiv0\pmod6$ かつ $s_B\equiv3\pmod4$。このとき、$A$ と $B^4$ の正規閉包の任意の元を右に掛けても不達が続く。さらに $k\equiv6\pmod{18}$ では、第二段を渡るなら、同じ $w$ で $s_A\not\equiv0\pmod7$ と $s_B\not\equiv3\pmod4$ の両方が必要になる。前者は以前の9点作用から従う。たとえば $k=6$ の $AB$ は両方の個数条件を満たすが、前回の全配置の定理がこれを排除する。[11点検査の正確な範囲と二つの必要条件](AK3LiftInverseCorrection.lean)

$k=6$ で $B$ と $B^{-1}$ の間に $A^j$ を挟むと、$BA^jB^{-1}$ と $B^{-1}A^jB$ は、どちらも全整数 $j$ で第一段を通り、同じ第一語を固定した第二段は不達になる。前者では $j$ を7で、後者では4で割った余りをそれぞれ覆った。$j=3$ で二語の正味の個数は同じ $(3,0)$ になる。法7の一つの作用では前者の中間語が $6I$ に写り、$r,e$ のトレースは5と2になる。別の作用では後者の中間語が $6I$ に写り、トレースは4と6になる。それぞれ反対向きの中間語はスカラー行列にならない。[正負の向きと同じ指数を比較するLean証明](AK3LiftOppositePair.lean)

$fr^k B^h A^j B^{-h}$ への拡張も証明した。順向きは $k\equiv6\pmod{63},\ h\equiv1\pmod{84}$、逆向きは $k\equiv6\pmod8,\ h\equiv-1\pmod{276}$ で同じ結論になる。また $k\equiv6\pmod{60}$ で内側の $j$ が9の倍数なら、$fr^k A^i(gA^jg^{-1})A^\ell$ の $i,\ell$ を任意の整数、$g$ を元の自由群の任意の語にしても第二段は不達になる。これは以前の $A^9$ の共役を許した定理から従う。[周期を動かした定理と外側にも補正を入れる場合](AK3LiftOppositePair.lean)

$k=6$ で外側にも $A$ を置き、$u=fr^6 A^i(B^s A^j B^{-s})A^\ell$ とする。内側が $j=1$ なら、$s=1,-1$ のどちらでも、すべての整数 $i,\ell$ で第一段を通り、同じ $u$ を固定する第二段は不達になる。順向きでは $j\equiv1\pmod{12}$、逆向きでは $j\equiv1\pmod6$ の全体に同じ証明が効く。外側の指数対をそれぞれ法12の144組、法6の36組に分け、各組で不達を示す作用を検証した。たとえば順向きの $j=1$ で外側の $A$ 一つを左から右へ移すと、正味の個数は同じでも検査結果は変わる。法7の作用では左に置いたときだけ、法23の作用では右に置いたときだけ $u$ がスカラー行列に写る。[指数対の被覆と配置ごとの行列](AK3LiftOuterPowers.lean)

内側の $j$ が偶数で外側の和 $i+\ell$ が奇数なら、$B^s$ を自由群の任意の語 $g$ に替えた $u=fr^6 A^i(gA^jg^{-1})A^\ell$ でも、第一段を通り第二段は不達になる。法251の作用で $A^2$ は $-I$、$fr^6 A$ は $8I$ に写る。中心で割ると内側はどの $g$ に対しても消え、外側に残る $A$ が $fr^6$ を打ち消す。二段とも渡れるならこの作用で $r,e$ は共役になるはずだが、トレースは51と35に分かれる。さらに $s=\pm1$ に戻すと、$j\equiv4\pmod6$ で第二段を渡るには、外側の $(i,\ell)$ は法6で順向きなら $(0,0)$、逆向きなら $(4,0)$ でなければならない。この必要条件に残った配置も、冒頭の `forward_four_mod_six` と `backward_one_mod_three` が $j\equiv4\pmod6$ 全体で排除する。[任意の共役語に効く偶奇条件と法6で残る配置](AK3LiftOuterPowers.lean)

三段経路で両側を通れる補正 $c$ の存在は未決。原始語が初めて現れる右乗法4回目の枝では、別担当が同じ補正で三つの係数を同時に0にできるかを調べている。[別担当の対象と検証範囲](https://github.com/kushuel-pixel/vesta-lean-verification/blob/ed6c3190e69b4149beb393dcc70f7732a28a25c9/research/ak3-central-edges/2026-11-21/AK3_HOME_EXIT_PRIMITIVE_FOUR_2026-11-29/18-triple/START_HERE_ja.md)
