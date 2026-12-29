Source : Poly de Maths Discrètes, 
Dans tout ce qui suit, $\mathbb{F}_q$ va être un corps fini de $q = 2^d$ éléments.

Proposition 16

$\mathbb{F}_q$ est l'ensemble des racines du polynôme $X^q - X$.

Démonstration : Le groupe multiplicatif de $\mathbb{F}_q$ est d'ordre $|\mathbb{F}_q \setminus \lbrace 0 \rbrace| = q - 1$. D'après le théorème de Lagrange pour tout $x \in \mathbb{F}_q \setminus \lbrace 0 \rbrace$, $x^{q-1} = 1$, donc tout $x \in \mathbb{F}_q \setminus \lbrace 0 \rbrace$ est une racine du polynôme $X^{q-1} - 1$. Puisque le polynôme $X^{q-1} - 1$ admet exactement $q - 1$ racines, l'ensemble $\mathbb{F}_q \setminus \lbrace 0 \rbrace$ est l'ensemble de ses racines et, par conséquent, $\mathbb{F}_q$ l'ensemble des racines du polynôme $X(X^{q-1} - 1) = X^q - X$.

le fichier Lean est le suivant : RacinesXqMoinsX.lean

Proposition 17

$(\mathbb{F}_q \setminus \lbrace 0 \rbrace, \cdot)$ est un groupe cyclique, c.à.d. $\exists \alpha \in \mathbb{F}_q \setminus \lbrace 0 \rbrace$ tel que

$$\mathbb{F}_q \setminus \lbrace 0 \rbrace = \lbrace 1, \alpha, \alpha^2, \ldots, \alpha^{q-2} \rbrace$$

Un élément générateur de $(\mathbb{F}_q \setminus \lbrace 0 \rbrace, \cdot)$ est appelé aussi élément primitif.

Démonstration : On pose $m$ égal au PPCM des ordres des éléments de $\mathbb{F}_q \setminus \lbrace 0 \rbrace$. On peut montrer qu'il existe un élément $\alpha$ d'ordre $m$. Comme tous les éléments $x$ vérifient $x^m = 1$, les $q - 1$ éléments non nuls du corps sont racines de $P(X) = X^m - 1$. Or un polynôme de degré $m$ possède au plus $m$ racines. Donc $q - 1 \leq m$. Mais, par Lagrange, $m$ divise $q - 1$. Donc $m \leq q - 1$. Finalement $m = q - 1$.

le fichier lean est : GroupeMultiplicatifCyclique.lean