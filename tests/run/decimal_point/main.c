#include "main.end.h"
#include <locale.h>

void main_useComma(void) {
    static const char *const names[] = {"de_DE.UTF-8", "de_DE.utf8", "fr_FR.UTF-8", "ps_AF.UTF-8", "de-DE"};
    for (int i = 0; i < 5; i++) {
        if (setlocale(LC_ALL, names[i])) return;
    }
}
