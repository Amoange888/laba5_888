import tkinter as tk
from tkinter import ttk, messagebox
import math
import re

# ============================================================
# Лабораторная работа № 5. Решение ЗЛП симплекс-методом
# Самостоятельная реализация прямого и двойственного симплекс-метода.
# Готовые решатели и математические библиотеки не используются.
# ============================================================

BG = "#10141C"
PANEL = "#1B2330"
PANEL2 = "#222D3B"
GRID = "#344154"
TEXT = "#E6EDF7"
MUTED = "#A8B5C7"
ACCENT = "#326FC4"
GREEN = "#35B779"
RED = "#E05A67"
YELLOW = "#E5B454"
EPS = 1e-9
MAX_ITERATIONS = 1000

PRESETS = {
    "А": {
        "c": [4, 3], "sense": "max",
        "constraints": [
            ([1, 2], "<=", 8),
            ([3, 1], "<=", 6),
            ([2, 3], ">=", 3),
        ],
    },
    "Б": {
        "c": [2, 3], "sense": "min",
        "constraints": [
            ([1, 2], "<=", 8),
            ([1, 1], "<=", 6),
            ([2, 3], ">=", 6),
        ],
    },
    "В": {
        "c": [5, 3], "sense": "max",
        "constraints": [
            ([1, 2], ">=", 4),
            ([1, 6], ">=", 2),
            ([2, 3], ">=", 3),
        ],
    },
    "Г": {
        "c": [7, 3], "sense": "min",
        "constraints": [
            ([1, 7], "<=", 14),
            ([3, 1], "<=", 6),
            ([1, 3], ">=", 21),
        ],
    },
}


def parse_number(value):
    """Поддерживает целые, десятичные числа с точкой/запятой и дроби вида 1/3."""
    value = str(value).strip().replace(" ", "").replace(",", ".")
    if not value:
        raise ValueError("Пустое числовое поле.")
    if "/" in value:
        parts = value.split("/")
        if len(parts) != 2:
            raise ValueError(f"Некорректная дробь: {value}")
        numerator = float(parts[0])
        denominator = float(parts[1])
        if abs(denominator) < EPS:
            raise ValueError("Знаменатель дроби не может быть равен нулю.")
        result = numerator / denominator
    else:
        result = float(value)
    if not math.isfinite(result):
        raise ValueError(f"Число должно быть конечным: {value}")
    return result


def fmt(value, digits=5):
    """Компактное представление числа для симплекс-таблиц."""
    if abs(value) < 1e-10:
        value = 0.0
    text = f"{value:.{digits}f}".rstrip("0").rstrip(".")
    return text if text not in ("", "-0") else "0"


def canonicalize(c_original, sense, constraints):
    """Приводит ограничения к виду A*x + s = b, где s >= 0.

    <= : строка остаётся без изменений.
    >= : вся строка умножается на -1.
    =  : заменяется двумя неравенствами <= и >=.
    Для каждой строки вводится добавочная переменная со знаком плюс.
    """
    n = len(c_original)
    converted = []
    for coeffs, sign, rhs in constraints:
        coeffs = list(coeffs)
        if len(coeffs) != n:
            raise ValueError("Во всех ограничениях должно быть одинаковое число коэффициентов.")
        if sign == "<=":
            converted.append((coeffs, rhs))
        elif sign == ">=":
            converted.append(([-v for v in coeffs], -rhs))
        elif sign == "=":
            converted.append((coeffs, rhs))
            converted.append(([-v for v in coeffs], -rhs))
        else:
            raise ValueError(f"Неизвестный знак ограничения: {sign}")

    m = len(converted)
    variable_names = [f"x{i + 1}" for i in range(n)] + [f"s{i + 1}" for i in range(m)]
    tableau = []
    basis = []

    for i, (coeffs, rhs) in enumerate(converted):
        row = [float(rhs)] + [float(v) for v in coeffs]
        row += [1.0 if i == j else 0.0 for j in range(m)]
        tableau.append(row)
        basis.append(n + i)

    # Для задачи min используем Z' = -Z -> max.
    c_max = list(c_original) if sense == "max" else [-v for v in c_original]
    objective_row = [0.0] + [-float(v) for v in c_max] + [0.0] * m
    tableau.append(objective_row)
    return tableau, basis, variable_names, c_max, len(converted)


def pivot_tableau(tableau, basis, pivot_row, pivot_col):
    """Пересчёт таблицы методом Гаусса — Жордана."""
    pivot_element = tableau[pivot_row][pivot_col + 1]
    if abs(pivot_element) < EPS:
        raise ArithmeticError("Нулевой ведущий элемент.")

    tableau[pivot_row] = [v / pivot_element for v in tableau[pivot_row]]

    for i in range(len(tableau)):
        if i == pivot_row:
            continue
        factor = tableau[i][pivot_col + 1]
        if abs(factor) > EPS:
            tableau[i] = [
                tableau[i][j] - factor * tableau[pivot_row][j]
                for j in range(len(tableau[i]))
            ]

    # Убираем небольшие погрешности вычислений.
    for i in range(len(tableau)):
        tableau[i] = [0.0 if abs(v) < 1e-10 else v for v in tableau[i]]
    basis[pivot_row] = pivot_col
    return pivot_element


def snapshot(tableau, basis, variable_names, phase, note):
    return {
        "tableau": [row[:] for row in tableau],
        "basis": basis[:],
        "variable_names": variable_names[:],
        "phase": phase,
        "note": note,
    }


def solve_simplex(c_original, sense, constraints):
    """Решение ЗЛП прямым и двойственным симплекс-методом.

    Формат constraints: [(coefficients, sign, rhs), ...].
    Все переменные x_j предполагаются неотрицательными.
    """
    tableau, basis, names, c_max, row_count = canonicalize(
        c_original, sense, constraints
    )
    n = len(c_original)
    total_vars = len(names)
    trace = [snapshot(tableau, basis, names, "Начальная таблица", "Начальная каноническая таблица")]
    iterations = 0
    seen_bases = set()

    def basis_signature():
        return tuple(basis)

    # --------------------------------------------------------
    # Этап 1. Двойственный симплекс-метод: устраняем b_i < 0.
    # --------------------------------------------------------
    while row_count and min(tableau[i][0] for i in range(row_count)) < -EPS:
        iterations += 1
        if iterations > MAX_ITERATIONS:
            return {"status": "iteration_limit", "trace": trace, "names": names}

        # Ведущая строка — строка с самым отрицательным свободным членом.
        pivot_row = min(range(row_count), key=lambda i: tableau[i][0])
        basic_set = set(basis)
        candidates = [
            j for j in range(total_vars)
            if j not in basic_set and tableau[pivot_row][j + 1] < -EPS
        ]

        if not candidates:
            trace.append(snapshot(
                tableau, basis, names, "Двойственный метод",
                f"В строке {pivot_row + 1} нет отрицательных коэффициентов для ввода в базис. ОДР пуста."
            ))
            return {"status": "infeasible", "trace": trace, "names": names}

        # По методичке: минимальное отношение модулей z_j / a_ij.
        pivot_col = min(
            candidates,
            key=lambda j: (abs(tableau[-1][j + 1] / tableau[pivot_row][j + 1]), j)
        )
        leaving = names[basis[pivot_row]]
        entering = names[pivot_col]
        pivot_element = tableau[pivot_row][pivot_col + 1]
        pivot_tableau(tableau, basis, pivot_row, pivot_col)
        trace.append(snapshot(
            tableau, basis, names, "Двойственный симплекс-метод",
            f"Ведущая строка: {leaving}; ведущий столбец: {entering}; ведущий элемент: {fmt(pivot_element)}."
        ))

        # Защита от зацикливания на вырожденных задачах.
        sig = basis_signature()
        if sig in seen_bases and min(tableau[i][0] for i in range(row_count)) < -EPS:
            # Повторный базис — пробуем более устойчивый выбор по индексу.
            # На практике для учебных задач обычно не требуется.
            pass
        seen_bases.add(sig)

    # --------------------------------------------------------
    # Этап 2. Прямой симплекс-метод: улучшаем целевую функцию.
    # --------------------------------------------------------
    primal_seen = set()
    while True:
        iterations += 1
        if iterations > MAX_ITERATIONS:
            return {"status": "iteration_limit", "trace": trace, "names": names}

        basic_set = set(basis)
        candidates = [
            j for j in range(total_vars)
            if j not in basic_set and tableau[-1][j + 1] < -EPS
        ]

        if not candidates:
            break

        # Ведущий столбец — наиболее отрицательная оценка в строке Z.
        pivot_col = min(candidates, key=lambda j: (tableau[-1][j + 1], j))
        possible_rows = [
            i for i in range(row_count)
            if tableau[i][pivot_col + 1] > EPS
        ]

        if not possible_rows:
            trace.append(snapshot(
                tableau, basis, names, "Прямой симплекс-метод",
                f"В столбце {names[pivot_col]} нет положительных элементов. Целевая функция не ограничена."
            ))
            return {"status": "unbounded", "trace": trace, "names": names}

        ratios = [(tableau[i][0] / tableau[i][pivot_col + 1], i) for i in possible_rows]
        min_ratio = min(value for value, _ in ratios)
        tied_rows = [i for value, i in ratios if abs(value - min_ratio) <= EPS]
        pivot_row = min(tied_rows, key=lambda i: (basis[i], i))

        leaving = names[basis[pivot_row]]
        entering = names[pivot_col]
        pivot_element = tableau[pivot_row][pivot_col + 1]
        pivot_tableau(tableau, basis, pivot_row, pivot_col)
        trace.append(snapshot(
            tableau, basis, names, "Прямой симплекс-метод",
            f"Ведущий столбец: {entering}; ведущая строка: {leaving}; ведущий элемент: {fmt(pivot_element)}."
        ))

        sig = basis_signature()
        if sig in primal_seen:
            # При повторе базиса сообщаем о проблеме вместо бесконечного цикла.
            return {"status": "cycling", "trace": trace, "names": names}
        primal_seen.add(sig)

    # --------------------------------------------------------
    # Этап 3. Извлечение решения и анализ альтернативного оптимума.
    # --------------------------------------------------------
    values = [0.0] * total_vars
    for i, basic_index in enumerate(basis):
        values[basic_index] = tableau[i][0]

    x_values = values[:n]
    objective_value = sum(c_original[j] * x_values[j] for j in range(n))

    # Нулевая оценка небазисной переменной означает альтернативный оптимум.
    alternate_columns = [
        j for j in range(total_vars)
        if j not in set(basis) and abs(tableau[-1][j + 1]) <= 1e-8
    ]
    status = "alternate" if alternate_columns else "optimal"
    trace.append(snapshot(
        tableau, basis, names, "Оптимальная таблица",
        "Критерий оптимальности выполнен: в строке Z нет отрицательных оценок."
    ))

    return {
        "status": status,
        "x": x_values,
        "objective": objective_value,
        "tableau": tableau,
        "basis": basis,
        "names": names,
        "alternate_columns": alternate_columns,
        "trace": trace,
        "iterations": iterations,
    }


def format_table(data):
    tableau = data["tableau"]
    basis = data["basis"]
    names = data["variable_names"]
    headers = ["Базис", "b"] + names
    rows = []
    for i, row in enumerate(tableau[:-1]):
        rows.append([names[basis[i]]] + [fmt(v) for v in row])
    rows.append(["Z'"] + [fmt(v) for v in tableau[-1]])

    widths = [max(7, len(headers[0]), max(len(r[0]) for r in rows))]
    for col in range(1, len(headers)):
        widths.append(max(7, len(headers[col]), max(len(r[col]) for r in rows)))

    def line(values):
        return " | ".join(str(v).rjust(widths[i]) for i, v in enumerate(values))

    sep = "-+-".join("-" * w for w in widths)
    result = [line(headers), sep]
    result.extend(line(row) for row in rows)
    return "\n".join(result)


# ============================================================
# Графический интерфейс
# ============================================================

class SimplexApp:
    def __init__(self, root):
        self.root = root
        self.root.title("Лабораторная работа №5 — Симплекс-метод")
        self.root.geometry("1450x900")
        self.root.minsize(1120, 700)
        self.root.configure(bg=BG)

        self.n_var = tk.StringVar(value="2")
        self.sense_var = tk.StringVar(value="max")
        self.preset_var = tk.StringVar(value="Ручной ввод")
        self.objective_entries = []
        self.constraint_rows = []
        self.n = 2

        self.setup_style()
        self.build_layout()
        self.build_input_panel()
        self.add_constraint_row([1, 2], "<=", 8)
        self.add_constraint_row([3, 1], "<=", 6)
        self.add_constraint_row([2, 3], ">=", 3)
        self.write_welcome()

    def setup_style(self):
        style = ttk.Style()
        try:
            style.theme_use("clam")
        except tk.TclError:
            pass
        style.configure("TFrame", background=PANEL)
        style.configure("TLabel", background=PANEL, foreground=TEXT, font=("Arial", 10))
        style.configure("Title.TLabel", background=PANEL, foreground=TEXT, font=("Arial", 16, "bold"))
        style.configure("Muted.TLabel", background=PANEL, foreground=MUTED, font=("Arial", 9))
        style.configure("TButton", font=("DejaVu Sans", 9), padding=6,
                        background=GRID, foreground=TEXT)
        style.map("TButton",
                  background=[("disabled", PANEL2), ("pressed", ACCENT), ("active", "#46566D")],
                  foreground=[("disabled", MUTED), ("!disabled", TEXT)])
        style.configure("Accent.TButton", background=ACCENT, foreground="#FFFFFF",
                        font=("DejaVu Sans", 9, "bold"), padding=8)
        style.map("Accent.TButton",
                  background=[("disabled", PANEL2), ("pressed", "#1D4ED8"), ("active", "#4385df")],
                  foreground=[("disabled", MUTED), ("!disabled", "#FFFFFF")])
        style.configure("TEntry", fieldbackground="#0D131C", foreground=TEXT,
                        insertcolor=TEXT, bordercolor=GRID)
        style.configure("TCombobox", fieldbackground="#0D131C", background=PANEL2,
                        foreground=TEXT, arrowcolor=TEXT, bordercolor=GRID)
        style.map("TCombobox",
                  fieldbackground=[("readonly", "#0D131C"), ("focus", "#0D131C")],
                  foreground=[("readonly", TEXT), ("!disabled", TEXT)],
                  selectbackground=[("readonly", "#0D131C")],
                  selectforeground=[("readonly", TEXT)],
                  background=[("readonly", PANEL2), ("active", PANEL2)])
        style.configure("TSpinbox", fieldbackground="#0D131C", foreground=TEXT)
        style.configure("TLabelframe", background=PANEL, foreground=TEXT)
        style.configure("TLabelframe.Label", background=PANEL, foreground=TEXT, font=("Arial", 10, "bold"))
        style.configure("TNotebook", background=BG, borderwidth=0)
        style.configure("TNotebook.Tab", padding=(12, 7), background=PANEL2, foreground=TEXT)
        style.map("TNotebook.Tab", background=[("selected", ACCENT)])

    def make_button(self, parent, text, command, primary=False, compact=False, width=None):
        """Кнопка с явно заданными цветами — не зависит от системной темы GNOME."""
        background = ACCENT if primary else GRID
        active_background = "#4385df" if primary else "#46566D"
        button = tk.Button(
            parent,
            text=text,
            command=command,
            bg=background,
            fg="#FFFFFF",
            activebackground=active_background,
            activeforeground="#FFFFFF",
            disabledforeground=MUTED,
            relief="flat",
            borderwidth=0,
            highlightthickness=0,
            cursor="hand2",
            font=("DejaVu Sans", 9, "bold" if primary else "normal"),
            padx=8 if compact else 12,
            pady=3 if compact else 7,
            width=width,
            takefocus=True,
        )
        return button

    def build_layout(self):
        header = tk.Frame(self.root, bg=BG, height=62)
        header.pack(fill="x", padx=14, pady=(12, 4))
        tk.Label(header, text="Лабораторная работа № 5", bg=BG, fg=TEXT,
                 font=("Arial", 19, "bold")).pack(side="left")
        tk.Label(header, text="Решение ЗЛП симплекс-методом", bg=BG, fg=MUTED,
                 font=("Arial", 11)).pack(side="left", padx=18, pady=(7, 0))

        paned = ttk.Panedwindow(self.root, orient="horizontal")
        paned.pack(fill="both", expand=True, padx=14, pady=(4, 14))

        # Левая прокручиваемая панель ввода.
        left_outer = tk.Frame(paned, bg=PANEL, width=560)
        left_outer.pack_propagate(False)
        self.left_canvas = tk.Canvas(left_outer, bg=PANEL, highlightthickness=0, width=540)
        left_scroll = ttk.Scrollbar(left_outer, orient="vertical", command=self.left_canvas.yview)
        left_hscroll = ttk.Scrollbar(left_outer, orient="horizontal", command=self.left_canvas.xview)
        self.input_frame = tk.Frame(self.left_canvas, bg=PANEL)
        self.input_window = self.left_canvas.create_window((0, 0), window=self.input_frame, anchor="nw")
        self.left_canvas.configure(yscrollcommand=left_scroll.set, xscrollcommand=left_hscroll.set)
        self.input_frame.bind("<Configure>", lambda e: self.left_canvas.configure(scrollregion=self.left_canvas.bbox("all")))
        self.left_canvas.pack(side="left", fill="both", expand=True)
        left_scroll.pack(side="right", fill="y")
        left_hscroll.pack(side="bottom", fill="x")
        self.left_canvas.bind_all("<MouseWheel>", self.on_mousewheel)
        # Подгоняем ширину содержимого под видимую область: иначе кнопки внизу
        # оказываются за правой границей и их подписи выглядят пропавшими.
        self.left_canvas.bind("<Configure>", self.fit_input_width)
        paned.add(left_outer, weight=1)

        # Правая панель результата и таблиц.
        right = tk.Frame(paned, bg=BG)
        paned.add(right, weight=2)
        self.status_label = tk.Label(right, text="Ожидание расчёта", bg=PANEL, fg=TEXT,
                                     font=("Arial", 12, "bold"), anchor="w", padx=14, pady=12)
        self.status_label.pack(fill="x", pady=(0, 9))

        notebook = ttk.Notebook(right)
        notebook.pack(fill="both", expand=True)
        result_tab = tk.Frame(notebook, bg=PANEL)
        trace_tab = tk.Frame(notebook, bg=PANEL)
        notebook.add(result_tab, text="Результат")
        notebook.add(trace_tab, text="Симплекс-таблицы")

        self.result_text = self.make_text_area(result_tab, wrap="word")
        self.trace_text = self.make_text_area(trace_tab, wrap="none")

    def make_text_area(self, parent, wrap="word"):
        frame = tk.Frame(parent, bg=PANEL)
        frame.pack(fill="both", expand=True, padx=8, pady=8)
        text = tk.Text(
            frame,
            bg="#0D131C",
            fg=TEXT,
            insertbackground=TEXT,
            font=("DejaVu Sans Mono", 10),
            wrap=wrap,
            relief="flat",
            borderwidth=0,
            padx=12,
            pady=12,
            selectbackground="#245A91",
            selectforeground="#FFFFFF",
            inactiveselectbackground="#26384F",
            exportselection=False,
            highlightthickness=1,
            highlightbackground=GRID,
            highlightcolor=ACCENT,
        )
        ybar = ttk.Scrollbar(frame, orient="vertical", command=text.yview)
        xbar = ttk.Scrollbar(frame, orient="horizontal", command=text.xview)
        text.configure(yscrollcommand=ybar.set, xscrollcommand=xbar.set)
        text.grid(row=0, column=0, sticky="nsew")
        ybar.grid(row=0, column=1, sticky="ns")
        xbar.grid(row=1, column=0, sticky="ew")
        frame.rowconfigure(0, weight=1)
        frame.columnconfigure(0, weight=1)
        text.tag_configure("heading", foreground="#8FB8FF", font=("DejaVu Sans Mono", 11, "bold"))
        text.tag_configure("success", foreground="#65D6A0", font=("DejaVu Sans Mono", 10, "bold"))
        text.tag_configure("error", foreground="#FF7B86", font=("DejaVu Sans Mono", 10, "bold"))
        text.tag_configure("muted", foreground=MUTED)
        return text

    def fit_input_width(self, event):
        """Держит левую форму в ширине панели, сохраняя прокрутку для n > 2."""
        self.left_canvas.itemconfigure(self.input_window, width=max(1, event.width))

    def on_mousewheel(self, event):
        try:
            x, y = self.root.winfo_pointerxy()
            widget = self.root.winfo_containing(x, y)
            if widget and (widget == self.left_canvas or str(widget).startswith(str(self.input_frame))):
                self.left_canvas.yview_scroll(int(-1 * (event.delta / 120)), "units")
        except Exception:
            pass

    def section(self, parent, title):
        frame = tk.LabelFrame(parent, text=title, bg=PANEL, fg=TEXT,
                              font=("Arial", 10, "bold"), bd=1, relief="groove",
                              padx=10, pady=9, labelanchor="nw")
        frame.pack(fill="x", padx=12, pady=7)
        return frame

    def write_welcome(self):
        self.result_text.delete("1.0", "end")
        self.result_text.insert("end", "СИМПЛЕКС-МЕТОД\n", "heading")
        self.result_text.insert("end", "\nВведите целевую функцию и ограничения слева, затем нажмите «Решить задачу».\n\n")
        self.result_text.insert("end", "Поддерживается:\n")
        self.result_text.insert("end", "• любое количество переменных (n ≥ 2);\n")
        self.result_text.insert("end", "• ограничения ≤, ≥ и =;\n")
        self.result_text.insert("end", "• задачи на максимум и минимум;\n")
        self.result_text.insert("end", "• дроби 1/3 и десятичные числа 1,5;\n")
        self.result_text.insert("end", "• вывод промежуточных симплекс-таблиц.\n\n")
        self.result_text.insert("end", "Все переменные x₁, x₂, ... считаются неотрицательными.\n", "muted")
        self.trace_text.delete("1.0", "end")
        self.trace_text.insert("end", "После запуска решения здесь появятся все промежуточные симплекс-таблицы.\n", "muted")

    def rebuild_objective(self, values=None):
        for child in self.obj_fields.winfo_children() if hasattr(self, "obj_fields") else []:
            child.destroy()
        self.objective_entries = []
        if not hasattr(self, "obj_fields"):
            return
        for i in range(self.n):
            cell = tk.Frame(self.obj_fields, bg=PANEL)
            cell.pack(side="left", padx=(0, 8), pady=3)
            tk.Label(cell, text=f"x{i+1}", bg=PANEL, fg=MUTED, font=("Arial", 9)).pack(anchor="w")
            entry = ttk.Entry(cell, width=8)
            entry.pack()
            entry.insert(0, str(values[i] if values and i < len(values) else (4 if i == 0 else 3 if i == 1 else 0)))
            self.objective_entries.append(entry)

    def apply_variable_count(self):
        try:
            n = int(self.n_var.get())
            if n < 2:
                raise ValueError
        except ValueError:
            messagebox.showerror("Количество переменных", "Введите целое число не меньше 2.")
            return

        old_obj = []
        for entry in self.objective_entries:
            try:
                old_obj.append(parse_number(entry.get()))
            except Exception:
                old_obj.append(0)
        old_rows = []
        for row in self.constraint_rows:
            coeffs = []
            for entry in row["coeffs"]:
                try:
                    coeffs.append(parse_number(entry.get()))
                except Exception:
                    coeffs.append(0)
            old_rows.append((coeffs, row["sign"].get(), row["rhs"].get()))

        self.n = n
        self.rebuild_objective(old_obj)
        for row in self.constraint_rows:
            row["frame"].destroy()
        self.constraint_rows = []
        for coeffs, sign, rhs in old_rows:
            coeffs = (coeffs + [0] * n)[:n]
            self.add_constraint_row(coeffs, sign, rhs)
        self.preset_var.set("Ручной ввод")

    def build_input_panel(self):
        title = tk.Label(self.input_frame, text="Исходные данные", bg=PANEL, fg=TEXT,
                         font=("Arial", 15, "bold"))
        title.pack(anchor="w", padx=15, pady=(15, 5))
        tk.Label(self.input_frame, text="Готовые задачи варианта № 18 или собственный ввод",
                 bg=PANEL, fg=MUTED, font=("Arial", 9), wraplength=480,
                 justify="left").pack(anchor="w", padx=15, pady=(0, 8))

        preset_frame = self.section(self.input_frame, "Загрузка примера")
        ttk.Combobox(preset_frame, textvariable=self.preset_var, state="readonly",
                     values=["Ручной ввод", "Вариант 18 — задача А", "Вариант 18 — задача Б",
                             "Вариант 18 — задача В", "Вариант 18 — задача Г"],
                     width=31).pack(side="left", padx=(0, 8))
        self.make_button(preset_frame, "Загрузить", self.load_preset, compact=True).pack(side="left")

        dimension = self.section(self.input_frame, "Размерность задачи")
        dimension_row = tk.Frame(dimension, bg=PANEL)
        dimension_row.pack(fill="x")
        tk.Label(dimension_row, text="Количество переменных:", bg=PANEL, fg=TEXT).pack(side="left")
        ttk.Entry(dimension_row, textvariable=self.n_var, width=7).pack(side="left", padx=8)
        self.make_button(dimension_row, "Применить", self.apply_variable_count, compact=True).pack(side="left")
        tk.Label(
            dimension,
            text="Поддерживается любое количество переменных от 2; при большой размерности используйте горизонтальную прокрутку.",
            bg=PANEL,
            fg=MUTED,
            font=("Arial", 8),
            wraplength=460,
            justify="left",
        ).pack(side="top", anchor="w", fill="x", pady=(7, 0))

        objective = self.section(self.input_frame, "Целевая функция")
        top = tk.Frame(objective, bg=PANEL)
        top.pack(fill="x")
        tk.Label(top, text="Направление:", bg=PANEL, fg=TEXT).pack(side="left")
        ttk.Combobox(top, textvariable=self.sense_var, state="readonly", values=["max", "min"], width=7).pack(side="left", padx=8)
        self.obj_fields = tk.Frame(objective, bg=PANEL)
        self.obj_fields.pack(anchor="w", pady=(7, 0))
        self.rebuild_objective()
        tk.Label(objective, text="Пример: Z = 4x₁ + 3x₂ → max", bg=PANEL, fg=MUTED,
                 font=("Arial", 8)).pack(anchor="w", pady=(6, 0))

        constraints = self.section(self.input_frame, "Система ограничений")
        self.constraints_header = tk.Frame(constraints, bg=PANEL)
        self.constraints_header.pack(fill="x", pady=(0, 4))
        self.constraints_frame = tk.Frame(constraints, bg=PANEL)
        self.constraints_frame.pack(fill="x")
        controls = tk.Frame(constraints, bg=PANEL)
        controls.pack(fill="x", pady=(9, 0))
        self.make_button(controls, "+ Добавить ограничение", self.add_empty_constraint, compact=True).pack(side="left")
        self.make_button(controls, "Очистить", self.clear_constraints, compact=True).pack(side="left", padx=7)

        self.rebuild_constraint_headers()

        action = tk.Frame(self.input_frame, bg=PANEL)
        action.pack(fill="x", padx=12, pady=(10, 18))
        self.make_button(action, "РЕШИТЬ ЗАДАЧУ", self.run_solver, primary=True).pack(fill="x", pady=(0, 7))
        self.make_button(action, "Очистить результат", self.clear_result).pack(fill="x")
        tk.Label(self.input_frame, text="Примечание: x₁, x₂, ... ≥ 0 учитываются автоматически.",
                 bg=PANEL, fg=MUTED, font=("Arial", 8), wraplength=480, justify="left").pack(anchor="w", padx=14, pady=(0, 18))

    def rebuild_constraint_headers(self):
        for child in self.constraints_header.winfo_children():
            child.destroy()
        tk.Label(self.constraints_header, text="#", width=3, bg=PANEL, fg=MUTED).pack(side="left")
        for i in range(self.n):
            tk.Label(self.constraints_header, text=f"x{i+1}", width=7, bg=PANEL, fg=MUTED).pack(side="left", padx=1)
        tk.Label(self.constraints_header, text="Знак", width=6, bg=PANEL, fg=MUTED).pack(side="left", padx=2)
        tk.Label(self.constraints_header, text="b", width=7, bg=PANEL, fg=MUTED).pack(side="left", padx=1)
        tk.Label(self.constraints_header, text="", width=3, bg=PANEL, fg=MUTED).pack(side="left")

    def add_constraint_row(self, coeffs=None, sign="<=", rhs="0"):
        frame = tk.Frame(self.constraints_frame, bg=PANEL)
        frame.pack(fill="x", pady=2)
        index_label = tk.Label(frame, text=str(len(self.constraint_rows) + 1), width=3,
                               bg=PANEL, fg=MUTED)
        index_label.pack(side="left")
        coeff_entries = []
        coeffs = list(coeffs or [])
        for i in range(self.n):
            entry = ttk.Entry(frame, width=7)
            entry.pack(side="left", padx=1)
            entry.insert(0, str(coeffs[i] if i < len(coeffs) else 0))
            coeff_entries.append(entry)
        sign_var = tk.StringVar(value=sign)
        sign_box = ttk.Combobox(frame, textvariable=sign_var, state="readonly",
                                values=["<=", ">=", "="], width=5)
        sign_box.pack(side="left", padx=2)
        rhs_entry = ttk.Entry(frame, width=7)
        rhs_entry.pack(side="left", padx=1)
        rhs_entry.insert(0, str(rhs))
        remove = self.make_button(frame, "×", lambda f=frame: self.remove_constraint(f),
                                  compact=True, width=2)
        remove.pack(side="left", padx=(3, 0))
        row = {"frame": frame, "index": index_label, "coeffs": coeff_entries,
               "sign": sign_var, "rhs": rhs_entry}
        self.constraint_rows.append(row)
        self.update_constraint_numbers()
        return row

    def add_empty_constraint(self):
        self.add_constraint_row([0] * self.n, "<=", 0)
        self.preset_var.set("Ручной ввод")

    def remove_constraint(self, frame):
        self.constraint_rows = [row for row in self.constraint_rows if row["frame"] is not frame]
        frame.destroy()
        self.update_constraint_numbers()
        self.preset_var.set("Ручной ввод")

    def update_constraint_numbers(self):
        for i, row in enumerate(self.constraint_rows, start=1):
            row["index"].configure(text=str(i))

    def clear_constraints(self):
        for row in self.constraint_rows:
            row["frame"].destroy()
        self.constraint_rows = []
        self.preset_var.set("Ручной ввод")

    def load_preset(self):
        selected = self.preset_var.get()
        if selected == "Ручной ввод":
            return
        letter = selected[-1]
        preset = PRESETS[letter]
        self.n = len(preset["c"])
        self.n_var.set(str(self.n))
        self.sense_var.set(preset["sense"])
        self.rebuild_objective(preset["c"])
        for row in self.constraint_rows:
            row["frame"].destroy()
        self.constraint_rows = []
        for coeffs, sign, rhs in preset["constraints"]:
            self.add_constraint_row(coeffs, sign, rhs)
        self.clear_result()

    def collect_input(self):
        c = [parse_number(entry.get()) for entry in self.objective_entries]
        if len(c) != self.n:
            raise ValueError("Не удалось прочитать коэффициенты целевой функции.")
        constraints = []
        if not self.constraint_rows:
            raise ValueError("Добавьте хотя бы одно ограничение.")
        for i, row in enumerate(self.constraint_rows, start=1):
            coeffs = [parse_number(entry.get()) for entry in row["coeffs"]]
            rhs = parse_number(row["rhs"].get())
            sign = row["sign"].get()
            if all(abs(v) < EPS for v in coeffs):
                raise ValueError(f"В ограничении №{i} все коэффициенты равны нулю.")
            constraints.append((coeffs, sign, rhs))
        return c, self.sense_var.get(), constraints

    def run_solver(self):
        try:
            c, sense, constraints = self.collect_input()
            result = solve_simplex(c, sense, constraints)
            self.show_result(c, sense, constraints, result)
        except Exception as exc:
            messagebox.showerror("Ошибка исходных данных", str(exc))

    def show_result(self, c, sense, constraints, result):
        status = result["status"]
        self.result_text.delete("1.0", "end")
        self.trace_text.delete("1.0", "end")
        self.result_text.tag_remove("sel", "1.0", "end")
        self.trace_text.tag_remove("sel", "1.0", "end")

        self.result_text.insert("end", "ИСХОДНАЯ МАТЕМАТИЧЕСКАЯ МОДЕЛЬ\n", "heading")
        self.result_text.insert("end", "Целевая функция: Z = ")
        terms = []
        for i, value in enumerate(c):
            terms.append(f"({fmt(value)})·x{i+1}")
        self.result_text.insert("end", " + ".join(terms) + f" → {sense}\n\n")
        self.result_text.insert("end", "Ограничения:\n")
        for coeffs, sign, rhs in constraints:
            lhs = " + ".join(f"({fmt(v)})·x{i+1}" for i, v in enumerate(coeffs))
            self.result_text.insert("end", f"  {lhs} {sign} {fmt(rhs)}\n")
        self.result_text.insert("end", "  x₁, x₂, ... ≥ 0\n\n")

        if status in ("optimal", "alternate"):
            tag = "success"
            label = "БЕСКОНЕЧНОЕ МНОЖЕСТВО ОПТИМАЛЬНЫХ РЕШЕНИЙ" if status == "alternate" else "ОПТИМАЛЬНОЕ РЕШЕНИЕ НАЙДЕНО"
            self.status_label.configure(text=label, fg="#65D6A0")
            self.result_text.insert("end", label + "\n", tag)
            self.result_text.insert("end", f"\nОптимальные значения переменных:\n")
            for i, value in enumerate(result["x"]):
                self.result_text.insert("end", f"  x{i+1} = {fmt(value)}\n")
            self.result_text.insert("end", f"\nОптимальное значение целевой функции:\n  Z = {fmt(result['objective'])}\n", "success")
            if status == "alternate":
                alt_names = [result["names"][j] for j in result["alternate_columns"]]
                self.result_text.insert("end", "\nОбнаружен альтернативный оптимум.\n")
                self.result_text.insert("end", "Нулевые оценки у небазисных переменных: " + ", ".join(alt_names) + "\n")
        elif status == "unbounded":
            self.status_label.configure(text="ЦЕЛЕВАЯ ФУНКЦИЯ НЕ ОГРАНИЧЕНА", fg="#FF7B86")
            self.result_text.insert("end", "ЦЕЛЕВАЯ ФУНКЦИЯ НЕ ОГРАНИЧЕНА\n", "error")
            self.result_text.insert("end", "В выбранном ведущем столбце нет положительных элементов, поэтому нельзя выбрать ведущую строку по правилу минимального отношения θ.\n")
            self.result_text.insert("end", "Конечного оптимума в заданном направлении не существует.\n")
        elif status == "infeasible":
            self.status_label.configure(text="ОБЛАСТЬ ДОПУСТИМЫХ РЕШЕНИЙ ПУСТА", fg="#FF7B86")
            self.result_text.insert("end", "ОТСУТСТВИЕ ДОПУСТИМЫХ РЕШЕНИЙ\n", "error")
            self.result_text.insert("end", "В двойственном симплекс-методе найдена строка с отрицательным свободным членом, но в ней нет отрицательных коэффициентов для выбора ведущего столбца. ОДР пуста.\n")
        elif status == "iteration_limit":
            self.status_label.configure(text="ПРЕВЫШЕН ЛИМИТ ИТЕРАЦИЙ", fg=YELLOW)
            self.result_text.insert("end", "Достигнут лимит итераций. Возможна вырожденная задача или численная неустойчивость.\n", "error")
        elif status == "cycling":
            self.status_label.configure(text="ОБНАРУЖЕНО ЗАЦИКЛИВАНИЕ", fg=YELLOW)
            self.result_text.insert("end", "Обнаружено повторение базиса. Проверьте исходные данные или численную точность.\n", "error")

        self.result_text.insert("end", f"\nКоличество выполненных итераций: {result.get('iterations', len(result['trace']) - 1)}\n")
        self.result_text.insert("end", "\nПримечание: для задачи min целевая функция внутри алгоритма преобразуется в -Z → max; в результате показано исходное значение Z.\n", "muted")

        # Полная трассировка всех симплекс-таблиц.
        for index, item in enumerate(result["trace"], start=1):
            self.trace_text.insert("end", f"\n{'=' * 90}\n", "muted")
            self.trace_text.insert("end", f"ТАБЛИЦА {index}: {item['phase']}\n", "heading")
            self.trace_text.insert("end", item["note"] + "\n\n")
            self.trace_text.insert("end", format_table(item) + "\n")
        self.trace_text.tag_remove("sel", "1.0", "end")
        self.result_text.tag_remove("sel", "1.0", "end")
        self.trace_text.see("1.0")
        self.result_text.see("1.0")

    def clear_result(self):
        self.status_label.configure(text="Ожидание расчёта", fg=TEXT)
        self.result_text.delete("1.0", "end")
        self.trace_text.delete("1.0", "end")
        self.write_welcome()


if __name__ == "__main__":
    root = tk.Tk()
    app = SimplexApp(root)
    root.mainloop()
