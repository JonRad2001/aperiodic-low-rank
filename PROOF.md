# The arguments

An automaton has state set $Q$ with $n$ elements. Letters act on the right, so $xw$ is the state reached from $x$ by the word $w$. All automata are complete, deterministic, strongly connected and aperiodic. Aperiodic means that $x w^m=x w^{m+1}$ for all $x$, all words $w$ and large $m$. We use one consequence all the time. **If a word permutes a set of states, it fixes each of them.**

A partial order is *stable* if $x\le y$ implies $xa\le ya$ for every letter $a$. In a strongly connected automaton with $N$ states a shortest path to a set of $s$ states has length at most $N-s$.

## 1. The order inside a minimal congruence

Let $E$ be a minimal congruence above equality, with $c$ classes. There is a stable partial order whose connected components are exactly the classes of $E$.

To find it, look at ordered pairs $(x,y)$ of different $E$-equivalent states. Letters act on such pairs until the two states merge. Take a terminal strongly connected component $K$ of this action. Among the words that keep some pair of $K$ apart choose one of least rank, extend it so that it returns to that pair $e$, and pass to an idempotent power $f$. If another pair $e'\in K$ were contained in $Qf$, choose $v$ with $ev=e'$. Then $vf$ permutes $Qf$ and must be the identity there, although it moves $e$ to $e'$. So $e$ is the only pair of $K$ inside $Qf$. A directed cycle in $K$ could be sent to $e$ and then to $Qf$ by $f$, where it would become a closed walk along the single directed edge $e$. That is impossible. So $K$ generates a partial order. Its components form a congruence between equality and $E$, and minimality gives $E$.

Results of this kind are due to Trahtman and Volkov, see [SOURCES.md](SOURCES.md).

## 2. Merging the classes of a congruence

**Theorem.** Let $E$ be a congruence with $c$ classes. Suppose one class has at most three states or all have at most five. Then every class can be merged by a word of length at most $n-c$.

*Reduction to minimal congruences.* If $D$ lies strictly between equality and $E$ and has $d$ classes, apply the statement to $E/D$ on the quotient by $D$ and then to $D$. The costs add up to $(d-c)+(n-d)$. The size condition passes to both steps. If $E$ has a class with a single state, a shortest path to such classes in the quotient visits only classes with at least two states before it ends. There are at most $n-c$ of these. So let $E$ be minimal with all classes of size at least two, and take the order from Section 1.

*A class with a least or greatest element.* Let $L$ and $G$ count the classes with a least and a greatest element. Reverse the order if necessary so that $G\ge L$, and suppose $G>0$. There are at least $2c-L$ minimal states. Go to a class with a greatest element $z$ in at most $c-G$ steps, then send $z$ to a minimal state in at most $n-(2c-L)$ steps. Everything below $z$ arrives at the same state. The total is at most $n-c-(G-L)$. A connected class with two or three states always has a least or a greatest element. This settles the first condition.

*No such class.* Now every class has at least two minimal and two maximal states. If a letter maps a whole class to a set with a common lower bound, go to that class, apply the letter and send the bound to a maximal state. This costs at most $(c-1)+1+(n-2c)=n-c$. The dual statement holds as well. So assume that no letter does this.

Under the second condition each class has two or three minimal states, and likewise maximal ones. Let $t$ and $u$ be the numbers of classes with three minimal and three maximal states. Reverse the order if necessary so that $t\le u$. For each letter $a$ and each minimal $x$ choose a minimal state $p_a(x)$ below $xa$. If two different minimal states of a class can be made to collide by some choice, choose such a collision.

*Three minimal states cannot be permuted.* Suppose $p_a$ is a bijection between the minimal states of two classes with three of them each. Any minimal $x$ has a common upper bound $z$ with some other minimal $y$, because the class is connected. If $xa$ were maximal, then $za=xa\ge ya$, and a minimal state below $ya$ could have been chosen for both $x$ and $y$. That is a collision. So no minimal state goes to a maximal one. The target class has five states, three minimal and two maximal, and nothing in between. Hence $a$ itself agrees with $p_a$ on these minimal states. A projected word that returns to a class and permutes its three minimal states is therefore an actual permutation, thus the identity.

*Counting visits.* Take a shortest word whose projection merges all minimal states of the given class. Before the end the images are sets with at least two elements, and no set occurs twice. A class with two minimal states is visited at most once. Suppose a class with three minimal states were visited at times $i<j<k$, and let $g$ be the projected action from time $j$ to time $k$. If $g$ has rank three, it is the identity and the sets at times $j$ and $k$ agree. If $g$ has rank at most two, its whole image is the set at time $k$. Then the piece from $i$ to $j$ can be cut out. Both contradict the choice of the word. So the word has length at most $(c-t)+2t$. Its end state lies below the actual image of the class. Send it to one of the $2c+u$ maximal states. The total is at most

$$
(c+t)+n-(2c+u)=n-c-(u-t)\le n-c. \qquad\blacksquare
$$

Lean files: [Kongruenzen](Kongruenzen.lean) and the modules it imports, from [KongZahl](KongZahl.lean) to [KongTeilung](KongTeilung.lean).

## 3. A letter of rank at most five

**Theorem.** If some letter $a$ satisfies $|Qa|\le5$, there is a reset word of length at most $n-1$.

We use induction on $n$ and assume that there is no short reset word. The rank condition passes to quotients. So the quotient by a minimal congruence $E$ has a reset word of length at most $c-1$. Take the order from Section 1. Let $m$ and $M$ be the numbers of minimal and maximal states, with $m\le M$ after reversing the order if necessary. A count as in Section 2 gives $2c\le m$ and $m+M\le n$. It also shows that no word of length at most $m-1$ maps $Q$ to a set with a common upper or lower bound. For lower bounds even the length $M-1$ is excluded.

*At most three minimal states.* Then $c=1$. This case is the theorem `connected_min_le_three` of Qwert-ly.

*The projection.* As above, follow a minimal state and replace every step by some minimal state below the true image. This action on the $m$ minimal states is strongly connected, and the projected path stays below the true path. It lets one count steps among $m$ states instead of $n$.

*Rank at most four.* The set $S=Qa$ contains states $x\le y\ge z\le w$ with $x,z$ and $y,w$ incomparable. So it consists of these four. Consider a word $h=va$ with $xh\ge z$. Either $Sh$ lies above $z$, or $hh$ is constant on $S$. In the second case $zh\ge x$. The words cannot swap $x$ and $z$, which forces $xh$ to be maximal in $S$ and to absorb everything in the next round. A suitable $v$ with at most $m/2$ letters exists, because the minimal states that $a$ sends above $x$ or above $z$ cover all minimal states. One of the two groups has at least half of them. The resulting word has length at most $n-1$ in both cases.

*Rank five, at least five minimal states.* $S$ is still connected and has no common bound. If it has two minimal elements, a similar argument applies with one additional element in the middle. If it has three minimal and two maximal elements $Y,W$, then short return words $h=va$ with $|v|\le m-3$ fix $Y$ and $W$. They also preserve the set $C$ of common lower neighbours of $Y$ and $W$. The cases $|C|=1,2,3$ are handled separately. In each case two short return words are combined into one that sends $S$ above a single state. The dual of the rank-four argument covers the remaining range $M\le2m-4$.

*Exactly four minimal states.* This is the delicate case. If $H_t$ denotes the set of states $z$ such that some word of length at most $t$ maps $Q$ above $z$, then $|H_t|+M\le t+1$ for $t<n$ whenever $H_t$ is nonempty. This leaves a finite question about maps of four points. Three tables with 52 search nodes in total settle it. Lean checks the tables in the kernel.

The full argument with all estimates is available in German.

| Note | Name in code comments | Content |
|---|---|---|
| [RankFive](docs/RankFive.de.md) | FuenfRang.md | Main argument for rank five |
| [RankFour](docs/RankFour.de.md) | VierRang.md | Rank four, with a version for preorders |
| [FourMinima](docs/FourMinima.de.md) | FuenfRand.md | Four minimal states and rank five |
| [TargetPair](docs/TargetPair.de.md) | VierPaar.md | Four minimal states with two targets |
| [Bounds](docs/Bounds.de.md) | Schranken.md | The sets $H_t$ and cycles of the projection |
| [Obstructions](docs/Obstructions.de.md) | Hindernis.md | Necessary structure of a smallest counterexample |
| [Congruences](docs/Congruences.de.md) | Kongruenzen.md | Section 2 above, with an example on 14 states |

Lean files: [FuenfRang](FuenfRang.lean) contains the induction. [FuenfRandEins](FuenfRandEins.lean) and [FuenfRandZweiDrei](FuenfRandZweiDrei.lean) treat four minimal states. The tables are [TafelNull](TafelNull.lean), [TafelPaar](TafelPaar.lean) and [TafelDicht](TafelDicht.lean).
