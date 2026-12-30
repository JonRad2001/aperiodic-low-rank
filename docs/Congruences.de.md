# Resetschranken beim Auflösen von Kongruenzklassen

Dieser Satz ist in [Kongruenzen.lean](../Kongruenzen.lean) formalisiert. Die allgemeine Längenschranke B2 bleibt offen.

## Satz

Sei A ein vollständiger, stark zusammenhängender, aperiodischer Automat mit n ≥ 1 Zuständen. Eine Kongruenz E ist eine Äquivalenzrelation, die jeder Buchstabe erhält. Sei c die Zahl der E-Klassen.

Unter jeder der folgenden zwei Voraussetzungen lässt sich **jede vorgegebene E-Klasse** mit höchstens n − c Buchstaben auf einen Punkt abbilden.

1. Mindestens eine E-Klasse hat höchstens drei Zustände.
2. Alle E-Klassen haben höchstens fünf Zustände.

Damit gilt in beiden Fällen

    rt(A) ≤ rt(A/E) + n − c.

Ein kürzestes Resetwort des Quotienten lässt sich also um höchstens n − c Buchstaben zu einem echten Reset ergänzen. Das ist stärker als die bloße Ungleichung. Die Klasse, in der der Quotientenreset endet, darf beliebig liegen.

Insbesondere vererbt sich B2 entlang einer Kette von Quotienten mit diesen Eigenschaften. Eine kleinste Widerlegung von B2 hat bei jeder Kongruenz außer Gleichheit alle Klassen mindestens vier Elemente groß und mindestens eine Klasse mit sechs oder mehr Elementen.

## 1. Reduktion auf minimale Kongruenzen

Alle Quotienten sind wieder stark zusammenhängend und aperiodisch. Jedes Paar x,y kann vereinigt werden. Für ein Wort u mit xu = y leistet dies bereits eine Potenz uᵏ, sobald uᵏ = uᵏ⁺¹ gilt. Nacheinander lassen sich so alle Zustände vereinigen und anschließend zu einem beliebigen Punkt schicken.

Wir induzieren über n − c. Für Gleichheit genügt das leere Wort. Liegt eine Kongruenz D echt zwischen Gleichheit und E, so seien d ihre Klassenzahl und E/D die durch E induzierte Kongruenz auf A/D. Beide kleineren Probleme A mit D und A/D mit E/D erfüllen dieselbe der beiden Voraussetzungen. Unter Voraussetzung 1 wählt man eine D-Klasse innerhalb der kleinen E-Klasse und auf dem Quotienten die Klasse aller D-Blöcke innerhalb dieser E-Klasse.

Im Quotienten A/D wird die vorgegebene E/D-Klasse in höchstens d − c Schritten auf einen D-Block geschickt. Diesen vereinigt man in höchstens n − d Schritten. Die Kosten addieren sich zu n − c.

Es genügt also eine minimale Kongruenz E über der Gleichheit, auch Atom genannt. Gibt es eine einelementige E-Klasse, so fährt man im Quotienten zur nächstgelegenen solchen Klasse. Ein kürzester Weg dorthin besucht vor seinem letzten Schritt nur verschiedene Klassen der Größe ≥ 2. Davon gibt es höchstens n − c. Wir dürfen im Weiteren annehmen, dass jede Klasse mindestens zwei Punkte enthält.

## 2. Eine stabile Ordnung mit genau den gewünschten Komponenten

Zum Nachrechnen folgt eine direkte Variante des üblichen Arguments über Zustandspaare. Man betrachte den gerichteten Graphen der geordneten Paare (x,y) mit x ≠ y und x E y. Ein Buchstabe wirkt auf beide Koordinaten, Ausgänge zur Diagonalen lässt man weg. Es gibt eine terminale starke Komponente K. Als Relation auf dem Zustandsraum ist K unter jedem Wort bis auf Kollaps stabil.

Wähle ein Wort kleinsten Ranges r unter den Wörtern, die mindestens ein K-Paar e verschieden lassen. Hänge einen Rückweg des Bildpaares zu e an. Der Rang bleibt r, weil e überlebt. Ersetze die Abbildung durch eine hinreichend hohe Potenz f, sodass f idempotent ist. Sie fixiert e koordinatenweise und hat weiterhin Rang r.

In Qf liegt genau ein K-Paar, nämlich e. Denn für ein anderes solches Paar e' wähle v mit ev = e'. Dann überlebt e unter fvf, da f jedes Element von Qf fixiert. Der Rang von fvf ist daher r. Mithin permutiert vf die Menge Qf. Jede durch ein Wort induzierte Permutation einer invarianten Teilmenge ist wegen der Aperiodizität die Identität. Das widerspricht evf = e' ≠ e.

Es gibt keinen gerichteten Zyklus in der Relation K auf Q. Sonst schicke eine seiner Kanten per Wort auf e und wende f an. Übrig bliebe ein geschlossener Gang nur aus Schleifen und mindestens einer Kopie der gerichteten Kante e. Ein solcher Gang ist unmöglich.

Die reflexive transitive Hülle von K ist somit eine stabile Halbordnung P. Die Zusammenhangskomponenten des ungerichteten Vergleichbarkeitsgraphen bilden eine Kongruenz, die echt über der Gleichheit liegt und E verfeinert. Wegen der Minimalität ist dies genau E. Insbesondere liegt jeder Vergleich innerhalb einer Klasse und ist jede Klasse in P zusammenhängend.

## 3. Endpunkte und ein gemeinsamer Vergleichspunkt

Jeder Punkt hat ein minimales Element unter sich und ein maximales über sich. Ein eindeutiges minimales Element einer Klasse ist daher ihr kleinstes Element. Dual gilt dies für das größte Element. Ein kürzester Weg zu einer nichtleeren Zielmenge der Größe s in einem stark zusammenhängenden N-Zustandsautomaten hat Länge höchstens N − s.

Seien L und G die Anzahlen der Klassen mit kleinstem bzw. größtem Element. Falls L + G > 0, drehe die Ordnung nötigenfalls um, sodass G ≥ L und G > 0. Es gibt mindestens 2c − L minimale Punkte. Fahre im Quotienten in höchstens c − G Schritten zu einer Klasse mit größtem Element z. Schicke z dann in höchstens n − (2c − L) Schritten zu irgendeinem minimalen Punkt. Die ganze Klasse wird dort vereinigt, denn alle ihre Punkte liegen unter z. Insgesamt braucht man höchstens n − c − (G − L) Schritte.

Jede zusammenhängende Klasse mit zwei oder drei Punkten hat mindestens einen dieser Endpunkte. Das beweist Voraussetzung 1 vollständig.

Von nun an habe keine Klasse einen Endpunkt. Dann hat jede mindestens zwei Minima und mindestens zwei Maxima. Bildet irgendein Buchstabe irgendeine Klasse auf eine Menge mit gemeinsamer unterer Schranke ab, so fahre zunächst im Quotienten zu dieser Klasse, wende den Buchstaben an und schicke die Schranke zu einem maximalen Punkt. Die Kosten betragen höchstens

    (c − 1) + 1 + (n − 2c) = n − c.

Analog genügt eine gemeinsame obere Schranke. Wir dürfen damit annehmen, dass für jeden Buchstaben und jede Klasse das Bild weder eine gemeinsame obere noch eine gemeinsame untere Schranke besitzt.

## 4. Die Fälle mit drei Minima

Unter Voraussetzung 2 ist in jeder Klasse die Zahl der Minima entweder zwei oder drei. Dasselbe gilt für die Maxima. Denn in einer nichttrivialen zusammenhängenden Klasse kann ein Punkt nicht zugleich minimal und maximal sein. Schreibe

    m = 2c + t,     M = 2c + u

für die Gesamtzahlen der Minima und Maxima. Dabei zählen t und u die Klassen mit drei Minima bzw. drei Maxima. Durch Umkehr der Ordnung erreichen wir t ≤ u.

Auf den minimalen Punkten wähle für jeden Buchstaben a eine deterministische Abbildung pₐ. Für jedes Minimum x muss pₐ(x) ein Minimum unter xa sein. Wähle getrennt je Quellklasse und Buchstabe. Falls sich zwei verschiedene Minima bei einer solchen Wahl vereinigen lassen, wähle eine solche Vereinigung. Eine einzige genügt. Die Abbildung pₐ führt in dieselbe Zielklasse wie a.

**Entscheidende Beobachtung.** Wirkt pₐ zwischen zwei Klassen mit je drei Minima bijektiv auf diesen Minima, dann stimmt es dort mit der tatsächlichen Wirkung von a überein.

Jedes Minimum x der Quellklasse hat mit einem anderen Minimum y eine gemeinsame obere Schranke z. Andernfalls wäre die Menge aller Punkte über x eine eigene Komponente. Denn unter jedem dieser Punkte läge dann nur das Minimum x, also gehörten auch alle kleineren Punkte zu dieser Menge.

Wäre xa maximal, müsste deshalb za = xa gelten und ya ≤ xa. Ein Minimum unter ya könnte als gemeinsamer Projektionswert von x und y gewählt werden. Wegen der Wahl von pₐ wäre die Projektion nicht bijektiv. Also geht kein Minimum auf einen maximalen Punkt. Die Zielklasse hat genau fünf Punkte, drei Minima und zwei Maxima. Es gibt keinen Punkt zwischen den beiden Ebenen. Somit gehen alle drei Minima auf Minima, wie behauptet.

Folglich ist jedes projizierte Rückkehrwort, das die drei Minima einer Klasse permutiert, dort die Identität. Unterwegs müssen drei verschiedene Minima erhalten bleiben. Daher werden ausschließlich Klassen mit drei Minima besucht und alle benutzten Schritte sind echte Wirkungen auf Minima. Aperiodizität schließt die nichttriviale Permutation aus.

## 5. Die Längenrechnung über Besuche

Sei X die vorgegebene Klasse. Wähle ein kürzestes Wort w, das in der Projektion alle Minima von X vereinigt. Es existiert, da ein echter Reset zu einem minimalen Punkt dies leistet. Allgemein folgt aus x ≤ y für ein Minimum x durch Induktion über Wörter v, dass das projizierte Bild von x unter dem echten Bild von y liegt.

Für jede Präfixlänge i vor der letzten sei Sᵢ die Menge der erreichten Minima. Sie liegt in einer einzigen Klasse und enthält mindestens zwei Elemente. Gleiche Mengen wiederholen sich nicht, weil man das Zwischenstück sonst löschen könnte.

Eine Klasse mit zwei Minima wird also höchstens einmal besucht. Eine Klasse mit drei Minima wird höchstens zweimal besucht. Angenommen, es gäbe vor dem Ende drei Besuche zu Zeiten i < j < k. Betrachte die projizierte Abbildung g des Stücks von j bis k auf **allen drei** Minima dieser Klasse.

* Hat g Rang drei, so ist sie die Identität. Das ergäbe Sⱼ = Sₖ.
* Hat g Rang höchstens zwei, so ist ihr gesamtes Bild Sₖ, weil Sₖ schon mindestens zwei Punkte hat. Dann gilt g(Sᵢ) ⊆ Sₖ. Man kann das Stück von i bis j löschen und den Rest von w weiterverwenden.

Beides widerspricht der Minimalität. Also ist die Länge von w höchstens (c − t) + 2t = c + t. Das erreichte Minimum ist eine gemeinsame untere Schranke für das echte Bild von X. Schicke es in höchstens n − M Schritten zu irgendeinem maximalen Punkt. Damit ist X vereinigt. Insgesamt gilt

    |w| + n − M ≤ c + t + n − (2c + u) = n − c − (u − t).

Das beweist Voraussetzung 2.

## 6. Was an der Zahl fünf wichtig ist

Die Besuchsrechnung funktioniert schon unter schwächeren Annahmen an eine gegebene stabile Ordnung, auch ohne Minimalität der Kongruenz. Es genügen zwei oder drei Minima je Komponente, mindestens so viele Maxima wie Minima insgesamt und eine zulässige Projektion ohne nichttriviale Permutation auf den drei Minima einer Komponente.

Die letzte Bedingung lässt sich beispielsweise ohne Größenbeschränkung sichern, wenn in jeder Komponente mit drei Minima jeder Punkt, der weder minimal noch maximal ist, mindestens zwei verschiedene Minima unter sich hat. Ein bijektiver Projektionsschritt zwischen zwei solchen Komponenten muss dann echt sein. Maximale Bilder scheiden wie in Abschnitt 4 aus. Andernfalls besäßen die drei Bilder zusammen mindestens vier mögliche Minimalvorgänger mit Vielfachheiten. Bei nur drei Zielminima erlaubte das eine Kollision.

Für vier Minima kann ein Rückkehrwort von Rang drei unterschiedliche zweielementige Teilmengen auf unterschiedliche zweielementige Teilmengen schicken. Die Abkürzung aus Abschnitt 5 greift dann nicht ohne Weiteres. Auch kann in größeren Klassen mit drei Minima ein Zwischenpunkt genau ein Minimum unter sich haben. Die Identität der projizierten Rückkehrpermutationen bedarf dort eines weiteren Arguments.

## 7. Beispiel außerhalb der zwei einfachen Tests

Der folgende Automat hat 14 Zustände. Jede Zeile gibt die Bilder von 0 bis 13 in dieser Reihenfolge an.

    a    0  1  3  3  4   5  6  7  8  9  10 11 12 13
    b    5  5  6  7  9   5  6  7  8  9  10 11 12 13
    c    6  5  6  8  7   5  6  7  8  9  10 11 12 13
    d    0  1  2  3  4   0  2  3  2  4  10 11 12 13
    e    0  1  2  3  4   1  0  4  3  1  10 11 12 13
    f   10 11 10 12 13   5  6  7  8  9  10 11 12 13
    g    0  1  2  3  4   5  6  7  8  9   0  1  3  4

Die drei Kongruenzklassen X,Y,Z sind die drei Spaltengruppen. Die strikten Vergleiche sind

    X    0<3, 0<4, 1<4, 2<3
    Y    5<7, 5<9, 6<7, 6<8
    Z    10<12, 10<13, 11<13.

Das Skript [examples.py](../tests/examples.py) prüft einen Teil davon nach. Eine frühere Rechnung bestätigte Zusammenhang, Stabilität, Minimalität der Kongruenz und sämtliche 2765 Elemente des Übergangsmonoids. Jede Abbildung erfüllt g⁴ = g⁵. Der Quotient hat Resetlänge 2, etwa durch df. Die echte Resetlänge beträgt 6, etwa durch dgbebe. Die drei Klassen einzeln haben kürzeste Vereinigungswörter der Längen 4, 4 und 5.

Kein Buchstabe bildet eine ganze Klasse auf eine Menge mit gemeinsamer unterer oder oberer Schranke ab. In beiden Richtungen der Ordnung gibt es jeweils sieben Minima und sieben Maxima. Die zwei nichttrivialen echten Teilprofile aus H3 sind {0,1}, {0,2} bzw. dual {7,8}, {7,9}. Mit der tatsächlichen Quotientenresetlänge q = 2 ergibt sich in beiden Richtungen B + q + c = 2 + 2 + 3 = 7 = M. Der strikte Zahlentest der Notiz 3308379 greift also für diese Ordnung nicht. Die allgemeinere Präfixbedingung der Notiz ist damit nicht widerlegt.

## 8. Abgrenzung

* [Volkov, B2, Seite 12](https://arxiv.org/pdf/2508.15655#page=12) fragt nach n − 1 für den ganzen Automaten. Der Satz hier liefert eine additive Reduktion auf kleinere Quotienten für die genannten Kongruenzen.
* [Trahtman, Lemmas 7 und 8](https://arxiv.org/pdf/2105.09105) sowie [Volkov, Proposition 3](https://elar.urfu.ru/bitstream/10995/112095/1/2-s2.0-38149023551.pdf) sind einschlägige Vorarbeiten zu stabilen Ordnungen. Der Aufbau in Abschnitt 2 beansprucht keine eigene Priorität.
* [Wolf, Abschnitt Congruences](https://zenodo.org/records/24207620) behandelt insbesondere den Fall einer durch einen Buchstaben vereinigbaren Klasse. Die dortige Schranke mit der Zahl der nichttrivialen Klassen kann dann besser sein. Hier genügt auch ein gemeinsamer Vergleichspunkt, und die Abschnitte 4 und 5 behandeln das Fehlen eines solchen Buchstabens.
* Die [öffentliche Diskussion zu R1.H3](https://lefttosolve.com/api/desk/board?problem=sync-aperiodic-strong-n-1.R1.H3), insbesondere Beiträge 3308114 und 3308379, betrachtet mehrere Komponenten mit beidseitigen Verzweigungen und zählt unter anderem Vorgängerprofile. Hier werden Besuche eines kürzesten projizierten Wortes jeweils innerhalb derselben Klasse beschränkt. Aperiodizität für beliebige Projektionen wäre falsch.

Eine frühere Fassung der beiden additiven Aussagen ist bei der bisherigen Suche nicht aufgefallen. Wissenschaftliche Erstpriorität ist damit nicht gesichert.
