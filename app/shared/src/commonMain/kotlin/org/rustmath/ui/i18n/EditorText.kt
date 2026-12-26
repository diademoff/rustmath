package org.rustmath.ui.i18n

import androidx.compose.ui.text.intl.Locale
import org.rustmath.model.LocaleDto

internal fun currentSystemLocale(): LocaleDto = LocaleDto.fromTag(Locale.current.language)

internal enum class EditorText(
    private val en: String, private val ru: String, private val es: String, private val fr: String,
    private val de: String, private val ar: String, private val zh: String, private val pt: String,
) {
    DEVICE_LANGUAGE("System language", "Язык системы", "Idioma del sistema", "Langue du système",
        "Systemsprache", "لغة النظام", "跟随系统", "Idioma do sistema"),
    REDUCE_MOTION("Reduce motion", "Уменьшить движение", "Reducir el movimiento", "Réduire les animations",
        "Bewegung reduzieren", "تقليل الحركة", "减弱动态效果", "Reduzir movimento"),
    PIN_KEYBOARD("Pin keyboard layout", "Закрепить раскладку", "Fijar distribución del teclado", "Épingler la disposition du clavier",
        "Tastaturbelegung anheften", "تثبيت تخطيط لوحة المفاتيح", "固定键盘布局", "Fixar layout do teclado"),
    KEYBOARD_PINNED("Keyboard layout pinned", "Раскладка закреплена", "Distribución del teclado fijada", "Disposition du clavier épinglée",
        "Tastaturbelegung angeheftet", "تم تثبيت تخطيط لوحة المفاتيح", "键盘布局已固定", "Layout do teclado fixado"),
    ENGINE("RustMath native engine", "Ядро RustMath", "Motor de RustMath", "Moteur RustMath",
        "RustMath-Rechenkern", "محرك RustMath", "RustMath 计算引擎", "Motor do RustMath"),
    UNAVAILABLE("Solver unavailable.", "Решатель недоступен.", "Motor de cálculo no disponible.", "Moteur de calcul indisponible.",
        "Rechenkern nicht verfügbar.", "محرك الحل غير متاح.", "求解器不可用。", "Motor de cálculo indisponível."),
    INVALID_RESPONSE("Could not read the solver response.", "Не удалось прочитать ответ решателя.",
        "No se pudo leer la respuesta del motor.", "Impossible de lire la réponse du moteur.",
        "Antwort des Rechenkerns nicht lesbar.", "تعذّرت قراءة استجابة محرك الحل.", "无法读取求解器的响应。", "Não foi possível ler a resposta do motor."),
    FAILED("Calculation failed.", "Ошибка вычисления.", "Error de cálculo.", "Échec du calcul.",
        "Berechnung fehlgeschlagen.", "تعذّر إجراء الحساب.", "计算失败。", "Falha no cálculo."),
    TOO_LONG("Formula is too long.", "Слишком длинная формула.", "La fórmula es demasiado larga.", "La formule est trop longue.",
        "Die Formel ist zu lang.", "الصيغة طويلة جدًا.", "公式过长。", "A fórmula é muito longa."),
    PARENTHESES("Match the opening and closing parentheses.", "Проверьте парные скобки ( и ).",
        "Comprueba los paréntesis de apertura y cierre.", "Vérifiez les parenthèses ouvrantes et fermantes.",
        "Prüfe die öffnenden und schließenden Klammern.", "تحقّق من تطابق الأقواس.", "请检查左右圆括号是否匹配。", "Confira os parênteses de abertura e fechamento."),
    IMAGINARY("Is iz₁ one name or a product? Use \\i z_1 for the imaginary unit.",
        "iz₁ — одно имя или произведение? Для мнимой единицы напишите \\i z_1.",
        "¿Es iz₁ un nombre o un producto? Usa \\i z_1 para la unidad imaginaria.",
        "iz₁ est-il un nom ou un produit ? Pour l’unité imaginaire, écrivez \\i z_1.",
        "Ist iz₁ ein Name oder ein Produkt? Schreibe \\i z_1 für die imaginäre Einheit.",
        "هل iz₁ اسم واحد أم حاصل ضرب؟ استخدم \\i z_1 للوحدة التخيلية.",
        "iz₁ 是单个名称还是乘积？如需使用虚数单位，请输入 \\i z_1。",
        "iz₁ é um nome ou um produto? Use \\i z_1 para a unidade imaginária."),
    DENOMINATOR("Group the denominator: 1/(2x) or (1/2)*x.", "Уточните знаменатель: 1/(2x) или (1/2)*x.",
        "Agrupa el denominador: 1/(2x) o (1/2)*x.", "Précisez le dénominateur : 1/(2x) ou (1/2)*x.",
        "Setze Klammern: 1/(2x) oder (1/2)*x.", "حدّد المقام: 1/(2x) أو (1/2)*x.",
        "请用括号明确分母：1/(2x) 或 (1/2)*x。", "Agrupe o denominador: 1/(2x) ou (1/2)*x."),
    CLOSE_ABS("Close the absolute value: |x|.", "Закройте модуль: |x|.", "Cierra el valor absoluto: |x|.",
        "Fermez la valeur absolue : |x|.", "Schließe die Betragsstriche: |x|.", "أغلق القيمة المطلقة: |x|.", "请补全绝对值符号：|x|。", "Feche o valor absoluto: |x|."),
    ARGUMENTS("Check function arguments and delimiters.", "Проверьте аргументы функций и скобки.",
        "Comprueba los argumentos de las funciones y los delimitadores.", "Vérifiez les arguments des fonctions et les délimiteurs.",
        "Prüfe die Funktionsargumente und Klammern.", "تحقّق من وسائط الدوال والأقواس.", "请检查函数参数和括号。", "Confira os argumentos das funções e os delimitadores."),

    QUADRATIC("Quadratic equation (2 methods)", "Квадратное уравнение (2 способа)", "Ecuación cuadrática (2 métodos)",
        "Équation du second degré (2 méthodes)", "Quadratische Gleichung (2 Verfahren)", "معادلة تربيعية (طريقتان)", "一元二次方程（2 种解法）", "Equação do 2º grau (2 métodos)"),
    CUBE_ROOT("Three-story fraction with cube root", "Трёхэтажная дробь с кубическим корнем", "Fracción de tres niveles con raíz cúbica",
        "Fraction à trois niveaux avec racine cubique", "Dreistufiger Bruch mit Kubikwurzel", "كسر من ثلاثة مستويات مع جذر تكعيبي", "含立方根的三层分式", "Fração de três níveis com raiz cúbica"),
    LINEAR_SYSTEM("3×3 linear system (5 methods)", "Система 3×3 (5 методов решения)", "Sistema lineal 3×3 (5 métodos)",
        "Système linéaire 3×3 (5 méthodes)", "Lineares 3×3-Gleichungssystem (5 Verfahren)", "نظام خطي 3×3 (5 طرق)", "三元一次方程组（5 种解法）", "Sistema linear 3×3 (5 métodos)"),
    PARAMETRIC("Parametric inequality", "Параметрическое неравенство", "Inecuación con parámetro", "Inéquation avec paramètre",
        "Ungleichung mit Parameter", "متباينة بمعامل متغيّر", "含参数的不等式", "Inequação com parâmetro"),
    RADICAL("Radical equation (4th root)", "Иррациональное уравнение (корень 4-й степени)", "Ecuación radical (raíz cuarta)",
        "Équation irrationnelle (racine quatrième)", "Wurzelgleichung (vierte Wurzel)", "معادلة جذرية (جذر رابع)", "根式方程（四次方根）", "Equação irracional (raiz quarta)"),
    SIGN_CHART("Quadratic inequality (sign chart)", "Квадратное неравенство (метод интервалов)", "Inecuación cuadrática (tabla de signos)",
        "Inéquation du second degré (tableau de signes)", "Quadratische Ungleichung (Vorzeichentabelle)", "متباينة تربيعية (جدول الإشارات)", "一元二次不等式（符号表）", "Inequação do 2º grau (quadro de sinais)"),
    CUBIC("Cubic equation", "Кубическое уравнение", "Ecuación cúbica", "Équation du troisième degré", "Kubische Gleichung", "معادلة تكعيبية", "一元三次方程", "Equação do 3º grau"),
    ADD_FRACTIONS("Fraction addition", "Сложение дробей", "Suma de fracciones", "Addition de fractions", "Brüche addieren", "جمع الكسور", "分数加法", "Adição de frações"),
    MIXED_NUMBERS("Mixed fractions", "Смешанные дроби", "Números mixtos", "Nombres mixtes", "Gemischte Zahlen", "أعداد كسرية", "带分数", "Números mistos"),

    LEFT("Move left", "Влево", "Mover a la izquierda", "Déplacer vers la gauche", "Nach links", "تحريك لليسار", "左移", "Mover para a esquerda"),
    RIGHT("Move right", "Вправо", "Mover a la derecha", "Déplacer vers la droite", "Nach rechts", "تحريك لليمين", "右移", "Mover para a direita"),
    UP("Move up", "Вверх", "Subir", "Monter", "Nach oben", "تحريك لأعلى", "上移", "Mover para cima"),
    DOWN("Move down", "Вниз", "Bajar", "Descendre", "Nach unten", "تحريك لأسفل", "下移", "Mover para baixo"),
    OR("or", "или", "o", "ou", "oder", "أو", "或", "ou"),
    SYSTEM("{ sys", "{ сист.", "{ sist.", "{ syst.", "{ Sys.", "{ نظام", "{ 方程组", "{ sist."),
    GCD("gcd", "НОД", "MCD", "PGCD", "ggT", "ق.م.أ", "最大公因数", "MDC"),
    LCM("lcm", "НОК", "mcm", "PPCM", "kgV", "م.م.أ", "最小公倍数", "MMC"),
    FACTOR("factor", "разлож.", "factor.", "décomp.", "zerl.", "تحليل", "分解", "fator."),
    TAYLOR("Taylor", "Тейлор", "Taylor", "Taylor", "Taylor", "تايلور", "泰勒", "Taylor"),
    DIVISION("Division", "Деление", "División", "Division", "Division", "قسمة", "除法", "Divisão"),
    SQUARE("Square", "Квадрат", "Cuadrado", "Carré", "Quadrat", "تربيع", "平方", "Quadrado"),
    MIXED_FRACTION("Mixed fraction", "Смешанная дробь", "Número mixto", "Nombre mixte", "Gemischte Zahl", "عدد كسري", "带分数", "Número misto"),
    FRACTION("Fraction", "Дробь", "Fracción", "Fraction", "Bruch", "كسر", "分数", "Fração"),
    OPEN("Open parenthesis", "Открывающая скобка", "Abrir paréntesis", "Parenthèse ouvrante", "Klammer auf", "فتح قوس", "左圆括号", "Abrir parêntese"),
    CLOSE("Close parenthesis", "Закрывающая скобка", "Cerrar paréntesis", "Parenthèse fermante", "Klammer zu", "إغلاق قوس", "右圆括号", "Fechar parêntese"),
    POWER("Power", "Степень", "Potencia", "Puissance", "Potenz", "أس", "乘方", "Potência"),
    MULTIPLY("Multiply", "Умножить", "Multiplicar", "Multiplier", "Multiplizieren", "ضرب", "乘", "Multiplicar"),
    SQRT("Square root", "Квадратный корень", "Raíz cuadrada", "Racine carrée", "Quadratwurzel", "جذر تربيعي", "平方根", "Raiz quadrada"),
    MINUS("Minus", "Минус", "Menos", "Moins", "Minus", "ناقص", "减", "Menos"),
    PI("Pi", "Пи", "Pi", "Pi", "Pi", "باي", "圆周率", "Pi"),
    ABS("Absolute value", "Модуль", "Valor absoluto", "Valeur absolue", "Betrag", "قيمة مطلقة", "绝对值", "Valor absoluto"),
    PERCENT("Percent", "Процент", "Porcentaje", "Pourcentage", "Prozent", "نسبة مئوية", "百分号", "Porcentagem"),
    DECIMAL("Decimal point", "Десятичный разделитель", "Separador decimal", "Séparateur décimal", "Dezimaltrennzeichen", "فاصلة عشرية", "小数点", "Separador decimal"),
    EQUALS("Equals", "Равно", "Igual", "Égal", "Gleich", "يساوي", "等于", "Igual"),
    PLUS("Plus", "Плюс", "Más", "Plus", "Plus", "زائد", "加", "Mais"),
    DEGREES("Degrees", "Градусы", "Grados", "Degrés", "Grad", "درجات", "度", "Graus"),
    SUM("Summation", "Сумма", "Sumatoria", "Somme", "Summe", "مجموع", "求和", "Somatório"),
    DOT("Dot product", "Скалярное произведение", "Producto escalar", "Produit scalaire", "Skalarprodukt", "ضرب قياسي", "点积", "Produto escalar"),
    CROSS("Cross product", "Векторное произведение", "Producto vectorial", "Produit vectoriel", "Kreuzprodukt", "ضرب اتجاهي", "叉积", "Produto vetorial"),
    MATRIX("Matrix", "Матрица", "Matriz", "Matrice", "Matrix", "مصفوفة", "矩阵", "Matriz"),
    PRIME("Prime", "Штрих", "Prima", "Prime", "Strich", "شرطة", "撇号", "Linha"),
    SUBSCRIPT("Subscript", "Нижний индекс", "Subíndice", "Indice", "Tiefstellung", "مؤشر سفلي", "下标", "Subscrito");

    operator fun get(locale: LocaleDto): String = when (locale) {
        LocaleDto.EN -> en
        LocaleDto.RU -> ru
        LocaleDto.ES -> es
        LocaleDto.FR -> fr
        LocaleDto.DE -> de
        LocaleDto.AR -> ar
        LocaleDto.ZH -> zh
        LocaleDto.PT -> pt
    }
}
